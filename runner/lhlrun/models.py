# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Stdlib-only clients for two model APIs, with tool calling and token accounting.

Two wires (``docs/PROTOCOL.md`` §6), non-streaming, over ``urllib.request``:

- ``responses``: OpenAI ``POST {base}/responses`` (and compatible servers);
- ``messages``: Anthropic ``POST {base}/messages``.

A ``ModelClient`` holds one attempt's state: the conversation in the wire's
own shape (append-only: every output goes back verbatim, reasoning and
thinking blocks included), the summed token counts, the time spent in HTTP
calls and the log of retries. Callers never branch on the wire.

Configuration comes from the environment (``ModelConfig.from_env``):
``LHL_API_BASE``, ``LHL_WIRE``, ``LHL_MODEL``, ``LHL_API_KEY`` and a few
optional knobs. The key is read from the environment at request time, sent in
a header, and never stored in the config or in any record; only the host of
the base URL is recorded.

Retries: HTTP 408, 429, 5xx (529 included), timeouts, dropped connections and
unreadable bodies are retried with exponential backoff and jitter, honouring
``Retry-After``. Each retry is logged (``logging``, logger ``lhlrun.models``)
and appended to ``ModelClient.retries``. A 429 also pauses every client that
shares the ``GlobalBackoff`` (one per process by default), so parallel
attempts back off together. A retry is attempted only if the wait leaves
``MIN_REQUEST_S`` of the attempt's deadline.

Token accounting (PROTOCOL §5), summed over the calls of an attempt:

- ``responses``: ``in`` = ``input_tokens``, ``cached_in`` =
  ``input_tokens_details.cached_tokens``, ``out`` = ``output_tokens``,
  ``reasoning`` = ``output_tokens_details.reasoning_tokens``;
- ``messages``: ``in`` = ``input_tokens`` + ``cache_read_input_tokens`` +
  ``cache_creation_input_tokens``, ``cached_in`` = ``cache_read_input_tokens``,
  ``out`` = ``output_tokens``, ``reasoning`` = ``null`` (not reported apart).
"""

from __future__ import annotations

import datetime
import email.utils
import http.client
import json
import logging
import os
import random
import ssl
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from email.message import Message
from typing import Any, Literal

log = logging.getLogger("lhlrun.models")

Wire = Literal["responses", "messages"]
WIRES: tuple[Wire, ...] = ("responses", "messages")

ENV_BASE = "LHL_API_BASE"
ENV_KEY = "LHL_API_KEY"
ENV_WIRE = "LHL_WIRE"
ENV_MODEL = "LHL_MODEL"
ENV_EFFORT = "LHL_REASONING_EFFORT"
ENV_MAX_OUTPUT = "LHL_MAX_OUTPUT_TOKENS"
ENV_THINKING = "LHL_THINKING"
ENV_THINKING_BUDGET = "LHL_THINKING_BUDGET"
ENV_TEMPERATURE = "LHL_TEMPERATURE"
#: Optional mutual TLS: a PEM holding the client certificate and its key,
#: and a CA bundle for the server, for gateways that authenticate the client
#: certificate instead of (or besides) an API key.
ENV_CLIENT_CERT = "LHL_CLIENT_CERT"
ENV_CA_FILE = "LHL_CA_FILE"
ENV_MAX_OVERLOAD_WAIT = "LHL_MAX_OVERLOAD_WAIT_S"

#: Used when ``LHL_API_BASE`` is unset.
DEFAULT_BASES: dict[Wire, str] = {
    "responses": "https://api.openai.com/v1",
    "messages": "https://api.anthropic.com/v1",
}

#: Sent as ``anthropic-version``. On this version the Messages API refuses
#: ``temperature``, ``top_p`` and ``top_k``: leave ``temperature`` unset there.
ANTHROPIC_VERSION = "2026-10-21"

#: ``max_tokens`` when unset: ``/v1/messages`` requires one. Thinking counts
#: against it. A non-streaming answer arrives whole, so a much larger cap only
#: risks the request timeout.
DEFAULT_MESSAGES_MAX_TOKENS = 16_000

#: Statuses worth resending the same request for.
RETRY_STATUSES = frozenset({408, 429, 500, 502, 503, 504, 529})

#: A retry is attempted only if this much of the deadline is left after the wait.
MIN_REQUEST_S = 30.0

#: Statuses meaning the server is overloaded or rate-limiting (not that the
#: request failed). Their back-off waits do not count against the attempt's
#: wall-clock limit (``ModelConfig.pause_on_overload``, PROTOCOL §10): the
#: attempt's clock stops while the server cannot serve it. They are bounded
#: by ``max_overload_wait_s`` per attempt instead of ``max_retries``.
OVERLOAD_STATUSES = frozenset({429, 503, 529})

ErrorKind = Literal["rate_limit", "http_error", "context_length", "timeout"]


class ModelError(Exception):
    """A request that produced no usable response.

    ``kind`` maps onto the record's stop reasons: ``rate_limit`` (429s past
    the retry budget), ``http_error`` (other HTTP or transport failures),
    ``context_length`` (the prompt overflowed the context window), ``timeout``
    (the attempt's deadline passed).
    """

    def __init__(self, kind: ErrorKind, detail: str, status: int | None = None) -> None:
        super().__init__(f"{kind}: {detail}")
        self.kind: ErrorKind = kind
        self.detail = detail
        self.status = status


@dataclass(frozen=True)
class ModelConfig:
    """One model route. Holds the *name* of the key's variable, never the key."""

    wire: Wire
    model: str
    base_url: str
    key_env: str = ENV_KEY
    max_output_tokens: int | None = None
    #: ``reasoning.effort`` (responses) or ``output_config.effort`` (messages).
    reasoning_effort: str | None = None
    #: ``messages`` only: the ``thinking`` object, sent verbatim, e.g.
    #: ``{"type": "adaptive"}`` or ``{"type": "enabled", "budget_tokens": 8000}``.
    thinking: Mapping[str, Any] | None = None
    temperature: float | None = None
    #: ``responses`` only: ``store``. ``False`` also asks for the reasoning
    #: items' encrypted content, so they can be replayed without server state.
    store: bool | None = None
    #: ``messages`` only: a top-level ``cache_control`` so each turn reads the
    #: prefix the previous one wrote.
    prompt_cache: bool = True
    anthropic_version: str = ANTHROPIC_VERSION
    request_timeout_s: float = 600.0
    max_retries: int = 8
    backoff_base_s: float = 2.0
    backoff_cap_s: float = 60.0
    #: Stop the attempt's clock during back-off waits on ``OVERLOAD_STATUSES``
    #: (and on the shared 429 back-off); ``False`` restores counting them.
    pause_on_overload: bool = True
    #: Total overload waiting allowed per attempt, in seconds.
    max_overload_wait_s: float = 7200.0
    #: Honour ``http(s)_proxy`` from the environment (urllib's default).
    use_env_proxy: bool = True
    #: Mutual TLS: path of a PEM with the client certificate and key.
    client_cert: str | None = None
    #: CA bundle verifying the server; ``None`` uses the system default.
    ca_file: str | None = None

    def __post_init__(self) -> None:
        if self.wire not in WIRES:
            raise ValueError(f"wire must be one of {WIRES}, got {self.wire!r}")
        if not self.model:
            raise ValueError("model is empty")
        split = urllib.parse.urlsplit(self.base_url)
        if split.scheme not in ("http", "https") or not split.hostname:
            raise ValueError(f"base_url is not an http(s) URL: {self.base_url!r}")

    @property
    def api_host(self) -> str:
        """The host of the base URL: the only part of the route recorded."""
        return urllib.parse.urlsplit(self.base_url).hostname or ""

    def api_key(self) -> str | None:
        """The key, read from the environment now."""
        return os.environ.get(self.key_env) or None

    @classmethod
    def from_env(cls, environ: Mapping[str, str] | None = None) -> ModelConfig:
        """Build a config from ``LHL_*`` variables (see the module docstring)."""
        env = os.environ if environ is None else environ
        wire_name = env.get(ENV_WIRE, "responses")
        if wire_name not in WIRES:
            raise ValueError(f"{ENV_WIRE} must be one of {WIRES}, got {wire_name!r}")
        wire: Wire = "messages" if wire_name == "messages" else "responses"
        model = env.get(ENV_MODEL, "")
        if not model:
            raise ValueError(f"{ENV_MODEL} is not set")
        thinking: Mapping[str, Any] | None = None
        if env.get(ENV_THINKING):
            parsed = json.loads(env[ENV_THINKING])
            if not isinstance(parsed, dict):
                raise ValueError(f"{ENV_THINKING} must be a JSON object")
            thinking = parsed
        elif env.get(ENV_THINKING_BUDGET):
            budget = int(env[ENV_THINKING_BUDGET])
            thinking = {"type": "enabled", "budget_tokens": budget}
        max_output = env.get(ENV_MAX_OUTPUT)
        temperature = env.get(ENV_TEMPERATURE)
        return cls(
            wire=wire,
            model=model,
            base_url=env.get(ENV_BASE) or DEFAULT_BASES[wire],
            max_output_tokens=int(max_output) if max_output else None,
            reasoning_effort=env.get(ENV_EFFORT) or None,
            thinking=thinking,
            temperature=float(temperature) if temperature else None,
            client_cert=env.get(ENV_CLIENT_CERT) or None,
            ca_file=env.get(ENV_CA_FILE) or None,
            max_overload_wait_s=float(env.get(ENV_MAX_OVERLOAD_WAIT) or 7200.0),
        )


@dataclass(frozen=True)
class Usage:
    """Token counts in the record's terms (PROTOCOL §5)."""

    input: int = 0
    output: int = 0
    cached_input: int = 0
    #: ``None`` until some response reports it.
    reasoning: int | None = None

    def __add__(self, other: Usage) -> Usage:
        if self.reasoning is None and other.reasoning is None:
            reasoning = None
        else:
            reasoning = (self.reasoning or 0) + (other.reasoning or 0)
        return Usage(
            self.input + other.input,
            self.output + other.output,
            self.cached_input + other.cached_input,
            reasoning,
        )

    def as_record(self) -> dict[str, int | None]:
        return {
            "in": self.input,
            "out": self.output,
            "cached_in": self.cached_input,
            "reasoning": self.reasoning,
        }


def _count(value: object) -> int:
    """A token count, or 0 for a missing or malformed field."""
    return value if isinstance(value, int) and not isinstance(value, bool) else 0


def responses_usage(usage: object) -> Usage:
    """A ``/v1/responses`` usage block (also accepts chat-style field names)."""
    if not isinstance(usage, dict):
        return Usage()
    inputs = usage.get("input_tokens", usage.get("prompt_tokens"))
    outputs = usage.get("output_tokens", usage.get("completion_tokens"))
    in_details = usage.get("input_tokens_details") or usage.get("prompt_tokens_details")
    out_details = usage.get("output_tokens_details") or usage.get("completion_tokens_details")
    cached = in_details.get("cached_tokens") if isinstance(in_details, dict) else None
    raw = out_details.get("reasoning_tokens") if isinstance(out_details, dict) else None
    reasoning = raw if isinstance(raw, int) and not isinstance(raw, bool) else None
    return Usage(_count(inputs), _count(outputs), _count(cached), reasoning)


def messages_usage(usage: object) -> Usage:
    """A ``/v1/messages`` usage block: the whole prompt is the three input fields."""
    if not isinstance(usage, dict):
        return Usage()
    read = _count(usage.get("cache_read_input_tokens"))
    written = _count(usage.get("cache_creation_input_tokens"))
    uncached = _count(usage.get("input_tokens"))
    return Usage(uncached + read + written, _count(usage.get("output_tokens")), read, None)


@dataclass(frozen=True)
class ToolSpec:
    """A function tool, wire-neutral: ``parameters`` is a JSON Schema object."""

    name: str
    description: str
    parameters: Mapping[str, Any]


@dataclass(frozen=True)
class ToolCall:
    """One tool call. ``arguments`` is ``None`` when ``raw`` is not a JSON object."""

    id: str
    name: str
    arguments: dict[str, Any] | None
    raw: str


#: Why a response is not a turn to act on (record stop reasons).
StopKind = Literal["max_output_tokens", "context_length", "refusal", "http_error"]


@dataclass(frozen=True)
class Reply:
    """One response, read: its tool calls, its text, and why it stopped early."""

    calls: list[ToolCall]
    text: str
    usage: Usage
    stop: StopKind | None = None
    stop_detail: str = ""
    served_model: str | None = None


@dataclass(frozen=True)
class RetryEvent:
    """One retried request: what failed (``429``, ``503``, ``timeout``, ...)."""

    kind: str
    wait_s: float

    def as_record(self) -> dict[str, object]:
        return {"kind": self.kind, "wait_s": round(self.wait_s, 3)}


class GlobalBackoff:
    """A pause shared by every client in the process, set by a 429."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._until = 0.0

    def pause(self, until: float) -> None:
        with self._lock:
            self._until = max(self._until, until)

    def remaining(self, now: float) -> float:
        with self._lock:
            return max(self._until - now, 0.0)


SHARED_BACKOFF = GlobalBackoff()


def retry_after(headers: Message | None, now: datetime.datetime | None = None) -> float | None:
    """The server's ``Retry-After`` in seconds (delta or HTTP-date), or None."""
    raw = headers.get("Retry-After") if headers is not None else None
    if not raw:
        return None
    try:
        return max(float(raw), 0.0)
    except ValueError:
        pass
    try:
        when = email.utils.parsedate_to_datetime(raw)
    except (TypeError, ValueError):
        return None
    current = now or datetime.datetime.now(datetime.UTC)
    return max((when - current).total_seconds(), 0.0)


@dataclass
class Conversation:
    """The history in the wire's shape. Only grows."""

    system: str
    history: list[dict[str, Any]]
    #: ``messages``: the user message collecting the current turn's results.
    open_results: list[dict[str, Any]] | None = None


def _error_message(detail: str) -> tuple[str | None, str | None]:
    """``error.code`` and ``error.message`` from an error body, if JSON."""
    try:
        parsed = json.loads(detail)
    except json.JSONDecodeError:
        return None, None
    error = parsed.get("error") if isinstance(parsed, dict) else None
    if not isinstance(error, dict):
        return None, None
    code, message = error.get("code"), error.get("message")
    return (
        code if isinstance(code, str) else None,
        message if isinstance(message, str) else None,
    )


def context_overflow(status: int, detail: str) -> bool:
    """Whether an HTTP error says the prompt overflowed the context window.

    OpenAI: 400 with ``error.code: context_length_exceeded``. Anthropic: 400
    whose message starts ``prompt is too long``, or 413 ``request_too_large``.
    Not retried: a retry resends the same bytes.
    """
    if status == 413:
        return True
    if status != 400:
        return False
    code, message = _error_message(detail)
    if code is None and message is None:
        return "context_length_exceeded" in detail or "prompt is too long" in detail
    return code == "context_length_exceeded" or (
        message is not None and message.startswith("prompt is too long")
    )


def _arguments(raw: str) -> dict[str, Any] | None:
    try:
        parsed = json.loads(raw)
    except json.JSONDecodeError:
        return None
    return parsed if isinstance(parsed, dict) else None


class _ResponsesWire:
    """``POST /v1/responses``: the conversation is a list of input items."""

    name: Wire = "responses"
    path = "/responses"

    def headers(self, cfg: ModelConfig, key: str | None) -> dict[str, str]:
        return {"authorization": f"Bearer {key}"} if key else {}

    def start(self, system: str, user: str) -> Conversation:
        message = {"role": "user", "content": [{"type": "input_text", "text": user}]}
        return Conversation(system, [message])

    def body(
        self, cfg: ModelConfig, conv: Conversation, tools: Sequence[ToolSpec]
    ) -> dict[str, Any]:
        body: dict[str, Any] = {
            "model": cfg.model,
            "instructions": conv.system,
            "input": conv.history,
        }
        if tools:
            body["tools"] = [
                {
                    "type": "function",
                    "name": tool.name,
                    "description": tool.description,
                    "parameters": dict(tool.parameters),
                }
                for tool in tools
            ]
        if cfg.max_output_tokens is not None:
            body["max_output_tokens"] = cfg.max_output_tokens
        if cfg.reasoning_effort is not None:
            body["reasoning"] = {"effort": cfg.reasoning_effort}
        if cfg.temperature is not None:
            body["temperature"] = cfg.temperature
        if cfg.store is not None:
            body["store"] = cfg.store
            if not cfg.store:
                body["include"] = ["reasoning.encrypted_content"]
        return body

    def read(self, conv: Conversation, response: dict[str, Any]) -> Reply:
        output = [item for item in response.get("output") or [] if isinstance(item, dict)]
        conv.history.extend(output)
        calls: list[ToolCall] = []
        texts: list[str] = []
        refused: list[str] = []
        for item in output:
            kind = item.get("type")
            if kind == "function_call":
                raw = item.get("arguments")
                text = raw if isinstance(raw, str) else json.dumps(raw)
                call_id = item.get("call_id") or item.get("id") or ""
                name = item.get("name")
                calls.append(ToolCall(str(call_id), str(name or ""), _arguments(text), text))
            elif kind == "message":
                for block in item.get("content") or []:
                    if not isinstance(block, dict):
                        continue
                    if block.get("type") == "refusal":
                        refused.append(str(block.get("refusal") or ""))
                    elif isinstance(block.get("text"), str):
                        texts.append(block["text"])
        usage = responses_usage(response.get("usage"))
        served = response.get("model") if isinstance(response.get("model"), str) else None
        stop, detail = self._stop(response)
        if stop is None and refused and not calls and not texts:
            stop, detail = "refusal", "; ".join(refused)[:500]
        return Reply(calls, "".join(texts), usage, stop, detail, served)

    @staticmethod
    def _stop(response: dict[str, Any]) -> tuple[StopKind | None, str]:
        status = response.get("status")
        if status == "incomplete":
            details = response.get("incomplete_details")
            reason = details.get("reason") if isinstance(details, dict) else None
            if reason == "max_output_tokens":
                return "max_output_tokens", "status incomplete: max_output_tokens"
            if reason == "content_filter":
                return "refusal", "status incomplete: content_filter"
            return "http_error", f"status incomplete: {reason}"
        if status == "failed":
            return (
                "http_error",
                f"status failed: {json.dumps(response.get('error'))[:500]}",
            )
        return None, ""

    def answer(self, conv: Conversation, results: Sequence[tuple[ToolCall, str]]) -> None:
        for call, text in results:
            conv.history.append(
                {"type": "function_call_output", "call_id": call.id, "output": text}
            )


class _MessagesWire:
    """``POST /v1/messages``: alternating user and assistant messages."""

    name: Wire = "messages"
    path = "/messages"

    def headers(self, cfg: ModelConfig, key: str | None) -> dict[str, str]:
        headers = {"anthropic-version": cfg.anthropic_version}
        if key:
            headers["x-api-key"] = key
        return headers

    def start(self, system: str, user: str) -> Conversation:
        return Conversation(system, [{"role": "user", "content": [{"type": "text", "text": user}]}])

    def body(
        self, cfg: ModelConfig, conv: Conversation, tools: Sequence[ToolSpec]
    ) -> dict[str, Any]:
        max_tokens = cfg.max_output_tokens
        body: dict[str, Any] = {
            "model": cfg.model,
            "max_tokens": DEFAULT_MESSAGES_MAX_TOKENS if max_tokens is None else max_tokens,
            "system": conv.system,
            "messages": conv.history,
        }
        if tools:
            body["tools"] = [
                {
                    "name": tool.name,
                    "description": tool.description,
                    "input_schema": dict(tool.parameters),
                }
                for tool in tools
            ]
        if cfg.reasoning_effort is not None:
            body["output_config"] = {"effort": cfg.reasoning_effort}
        if cfg.thinking is not None:
            body["thinking"] = dict(cfg.thinking)
        if cfg.temperature is not None:
            body["temperature"] = cfg.temperature
        if cfg.prompt_cache:
            body["cache_control"] = {"type": "ephemeral"}
        return body

    def read(self, conv: Conversation, response: dict[str, Any]) -> Reply:
        content = response.get("content")
        blocks: list[Any] = content if isinstance(content, list) else []
        conv.history.append({"role": "assistant", "content": blocks})
        conv.open_results = None
        calls: list[ToolCall] = []
        texts: list[str] = []
        for block in blocks:
            if not isinstance(block, dict):
                continue
            if block.get("type") == "tool_use":
                arguments = block.get("input")
                raw = json.dumps(arguments)
                parsed = arguments if isinstance(arguments, dict) else None
                calls.append(
                    ToolCall(
                        str(block.get("id") or ""),
                        str(block.get("name") or ""),
                        parsed,
                        raw,
                    )
                )
            elif block.get("type") == "text" and isinstance(block.get("text"), str):
                texts.append(block["text"])
        usage = messages_usage(response.get("usage"))
        served = response.get("model") if isinstance(response.get("model"), str) else None
        stop, detail = self._stop(response)
        return Reply(calls, "".join(texts), usage, stop, detail, served)

    @staticmethod
    def _stop(response: dict[str, Any]) -> tuple[StopKind | None, str]:
        reason = response.get("stop_reason")
        if reason in ("end_turn", "tool_use", "stop_sequence", None):
            return None, ""
        if reason == "max_tokens":
            return "max_output_tokens", "stop_reason max_tokens"
        if reason == "model_context_window_exceeded":
            return "context_length", "stop_reason model_context_window_exceeded"
        if reason == "refusal":
            details = json.dumps(response.get("stop_details"))[:500]
            return "refusal", f"stop_reason refusal: {details}"
        return "http_error", f"unhandled stop_reason {reason!r}"

    def answer(self, conv: Conversation, results: Sequence[tuple[ToolCall, str]]) -> None:
        for call, text in results:
            if conv.open_results is None:
                conv.open_results = []
                conv.history.append({"role": "user", "content": conv.open_results})
            conv.open_results.append(
                {"type": "tool_result", "tool_use_id": call.id, "content": text}
            )


_WIRES: dict[Wire, _ResponsesWire | _MessagesWire] = {
    "responses": _ResponsesWire(),
    "messages": _MessagesWire(),
}


@dataclass
class ModelClient:
    """One attempt's client: conversation, summed usage, HTTP time, retries.

    ``sleep``, ``clock`` and ``jitter`` are injectable for tests; ``clock``
    must be the same clock the caller's deadlines use (``time.monotonic``).
    """

    cfg: ModelConfig
    backoff: GlobalBackoff = SHARED_BACKOFF
    sleep: Callable[[float], None] = time.sleep
    clock: Callable[[], float] = time.monotonic
    jitter: Callable[[], float] = random.random
    usage: Usage = field(default_factory=Usage)
    #: Seconds spent inside HTTP requests (not in backoff waits).
    model_s: float = 0.0
    #: Seconds spent waiting on an overloaded or rate-limiting server
    #: (``OVERLOAD_STATUSES``, shared 429 back-off). With
    #: ``pause_on_overload`` the attempt's deadline moves by this much.
    overload_wait_s: float = 0.0
    calls: int = 0
    retries: list[RetryEvent] = field(default_factory=list)
    served_models: list[str] = field(default_factory=list)

    @property
    def wire(self) -> Wire:
        return self.cfg.wire

    def start(self, system: str, user: str) -> Conversation:
        """A new conversation: the system prompt and the first user message."""
        return _WIRES[self.cfg.wire].start(system, user)

    def add_results(self, conv: Conversation, results: Sequence[tuple[ToolCall, str]]) -> None:
        """Append the results of the last reply's calls, in call order."""
        _WIRES[self.cfg.wire].answer(conv, results)

    def send(
        self,
        conv: Conversation,
        tools: Sequence[ToolSpec] = (),
        deadline: float | None = None,
    ) -> Reply:
        """Send the conversation, append the reply to it, and read the reply.

        Raises ``ModelError`` when no usable response arrives.
        """
        wire = _WIRES[self.cfg.wire]
        body = json.dumps(wire.body(self.cfg, conv, tools)).encode("utf-8")
        response = self._post(wire.path, wire.headers(self.cfg, self.cfg.api_key()), body, deadline)
        reply = wire.read(conv, response)
        self.calls += 1
        self.usage = self.usage + reply.usage
        if reply.served_model and reply.served_model not in self.served_models:
            self.served_models.append(reply.served_model)
        return reply

    def _opener(self) -> urllib.request.OpenerDirector:
        handlers: list[urllib.request.BaseHandler] = []
        if not self.cfg.use_env_proxy:
            handlers.append(urllib.request.ProxyHandler({}))
        if self.cfg.client_cert or self.cfg.ca_file:
            context = ssl.create_default_context(cafile=self.cfg.ca_file)
            if self.cfg.client_cert:
                context.load_cert_chain(self.cfg.client_cert)
            handlers.append(urllib.request.HTTPSHandler(context=context))
        return urllib.request.build_opener(*handlers)

    def _wait(self, retries: int, asked: float | None) -> float:
        if asked is not None:
            return asked
        ceiling = min(self.cfg.backoff_cap_s, self.cfg.backoff_base_s * 2**retries)
        return ceiling * (0.5 + 0.5 * self.jitter())

    def _post(
        self, path: str, headers: dict[str, str], body: bytes, deadline: float | None
    ) -> dict[str, Any]:
        url = self.cfg.base_url.rstrip("/") + path
        opener = self._opener()
        attempt = 0
        counted = 0  # retries that count against ``max_retries``
        waited_at_entry = self.overload_wait_s

        def current_deadline() -> float | None:
            """The caller's deadline, moved by the overload waits of this call."""
            if deadline is None:
                return None
            if not self.cfg.pause_on_overload:
                return deadline
            return deadline + (self.overload_wait_s - waited_at_entry)

        def overload_budget_allows(wait: float) -> bool:
            return self.overload_wait_s + wait <= self.cfg.max_overload_wait_s

        while True:
            paused = self.backoff.remaining(self.clock())
            if paused > 0:
                if self.cfg.pause_on_overload:
                    if not overload_budget_allows(paused):
                        raise ModelError("rate_limit", "overload wait budget spent", 429)
                else:
                    dl = current_deadline()
                    if dl is not None and self.clock() + paused + MIN_REQUEST_S > dl:
                        raise ModelError("rate_limit", "global backoff outlasts the deadline", 429)
                log.info("waiting %.1fs on the shared rate-limit backoff", paused)
                self.sleep(paused)
                self.overload_wait_s += paused
            timeout = self.cfg.request_timeout_s
            dl = current_deadline()
            if dl is not None:
                timeout = min(timeout, dl - self.clock())
                if timeout <= 0:
                    raise ModelError("timeout", "attempt deadline reached before the request")
            request = urllib.request.Request(
                url,
                data=body,
                headers={"content-type": "application/json", **headers},
                method="POST",
            )
            started = self.clock()
            failure: tuple[str, ErrorKind, int | None, str, float | None]
            try:
                with opener.open(request, timeout=timeout) as response:
                    raw = response.read()
                self.model_s += self.clock() - started
                parsed = json.loads(raw)
                if not isinstance(parsed, dict):
                    raise json.JSONDecodeError("response is not an object", "", 0)
                return parsed
            except urllib.error.HTTPError as error:
                self.model_s += self.clock() - started
                detail = error.read().decode("utf-8", "replace")[:2000]
                status = error.code
                if context_overflow(status, detail):
                    raise ModelError("context_length", detail, status) from error
                if status not in RETRY_STATUSES:
                    raise ModelError("http_error", f"HTTP {status}: {detail}", status) from error
                kind: ErrorKind = "rate_limit" if status == 429 else "http_error"
                asked = retry_after(error.headers)
                failure = (str(status), kind, status, f"HTTP {status}: {detail}", asked)
            except (
                TimeoutError,
                urllib.error.URLError,
                ConnectionError,
                http.client.HTTPException,
            ) as error:
                self.model_s += self.clock() - started
                reason = getattr(error, "reason", error)
                label = "timeout" if isinstance(reason, TimeoutError) else "connection"
                failure = (
                    label,
                    "http_error",
                    None,
                    f"{type(error).__name__}: {reason}",
                    None,
                )
            except (json.JSONDecodeError, UnicodeDecodeError) as error:
                self.model_s += self.clock() - started
                failure = (
                    "bad_response",
                    "http_error",
                    None,
                    f"unreadable response: {error}",
                    None,
                )
            label, kind, status, detail, asked = failure
            overload = self.cfg.pause_on_overload and status in OVERLOAD_STATUSES
            wait = self._wait(attempt, asked)
            if overload:
                if not overload_budget_allows(wait):
                    raise ModelError(
                        kind, f"{detail} (overload wait budget of "
                        f"{self.cfg.max_overload_wait_s:.0f}s spent, {attempt} retries)", status)
            else:
                if counted >= self.cfg.max_retries:
                    raise ModelError(kind, f"{detail} (after {attempt} retries)", status)
                dl = current_deadline()
                if dl is not None and self.clock() + wait + MIN_REQUEST_S > dl:
                    if kind == "http_error" and label == "timeout":
                        raise ModelError("timeout", detail, status)
                    raise ModelError(kind, f"{detail} (no time left to retry)", status)
                counted += 1
            if status == 429:
                self.backoff.pause(self.clock() + wait)
            attempt += 1
            self.retries.append(RetryEvent(label, wait))
            log.warning(
                "%s %s: retry %d/%d in %.1fs (%s)",
                self.cfg.wire,
                label,
                attempt,
                self.cfg.max_retries,
                wait,
                detail[:200],
            )
            if status != 429:
                self.sleep(wait)
                if overload:
                    self.overload_wait_s += wait
            # A 429 waits at the top of the loop, on the shared backoff.
