-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

/-
  `lhl-elab`: the one elaboration of a grade (docs/PROTOCOL.md §3.1, step 2).

      lhl-elab FILE --olean OUT.olean --json OUT.json [--module NAME] [--template]
               [--progress P.jsonl]

  Elaborates FILE command by command (`Elab.async` off, so theorem bodies and
  their kernel checks run on this thread), meters `IO.getNumHeartbeats`
  around every command, and writes:

  * `OUT.olean`, the module `NAME` (default `Task`), only if no command
    produced an error; otherwise any file at that path is deleted;
  * `OUT.json`: `ok`, the error count, the messages (`severity`, `pos`
    as `line:col`, `kind` when Lean tags the message, e.g.
    `linter.unusedSimpArgs`, and `data`: whole up to 400000 characters,
    else its first 100000 and last 300000; after 4 MB of `data`, later
    messages keep their first 4000 and last 16000 characters; the runner
    shortens them goal by goal, keeping every `⊢` line it can; at most 200 messages, errors first, each group
    in emission order), heartbeats (`total` over the commands, `max_decl`
    the largest command, `header` apart, per command
    `line`/`text`/`heartbeats`), `elab_ms`; with `--template`, also
    `offered`: every theorem of the module whose proof uses `sorryAx`, with
    its pretty-printed type (the frozen statement);
  * with `--progress P.jsonl`, one line per command as elaboration goes:
    `{"start": line, "text": …}` before the command, then
    `{"done": line, "heartbeats": …, "messages": […]}` after it, flushed
    each time.  It is what is left when the process is killed (timeout,
    memory cap): the messages so far and the command being elaborated.

  `OUT.olean` and `OUT.json` are written last, after every command ran, and
  replace what the elaborated code may have written at those paths.
  Everything in the JSON and in the progress file is informational: user
  code runs in this process.  The verdict is `lhl-check`'s, on the
  `.olean`, in a process without user code.

  Without `--template`, variables print as `"x"` rather than
  `{ name := "x" }` (`LhlGrade.Pretty`); the frozen statements are printed
  with `--template`, so they keep Lean's default printing.

  Heartbeats are in `maxHeartbeats` units (raw / 1000).  Exit code: 0 when
  the `.olean` was written, 1 when the file has errors, 2 on bad usage.
-/
import LhlGrade.Util
import LhlGrade.Pretty

open Lean Elab Frontend LhlGrade

/-- One elaborated command. -/
structure Row where
  line : Nat
  text : String
  heartbeats : Nat

/-- The first source line of `stx`, trimmed. -/
def headline (input : String) (stx : Syntax) : String :=
  match stx.getPos?, stx.getTailPos? with
  | some start, some stop =>
    let text := String.Pos.Raw.extract input start stop
    -- a doc comment opens the command: show what follows it
    let text := if text.startsWith "/--" then
        match text.splitOn "-/" with
        | _ :: rest@(_ :: _) => ("-/".intercalate rest).trimAscii.toString
        | _ => text
      else text
    cut (text.splitOn "\n").head!.trimAscii.toString 120
  | _, _ => ""

def severityString : MessageSeverity → String
  | .information => "info"
  | .warning => "warning"
  | .error => "error"

/-- At most `head + tail` characters of `s` (plus a marker): its head and
    its tail around a marker saying how many characters were dropped. -/
def cutMiddle (s : String) (head tail : Nat) : String :=
  let n := s.length
  if n ≤ head + tail then s
  else (s.take head).toString ++ s!"\n⟨… {n - head - tail} characters elided …⟩\n" ++
    (s.drop (n - tail)).toString

/-- The messages kept in the JSON. -/
def maxShown : Nat := 200

/-- Characters of message data after which each message is cut short. -/
def dataBudget : Nat := 4000000

/-- The JSON of a message, its `data` cut (`OUT.json` above) given the
    characters `used` so far; also the characters it adds. -/
def messageJson (m : Message) (used : Nat) : IO (Json × Nat) := do
  let text ← m.data.toString
  let kind := m.data.kind
  let data := if used < dataBudget then cutMiddle text 100000 300000 else cutMiddle text 4000 16000
  let fields : List (String × Json) := [("severity", severityString m.severity),
    ("pos", s!"{m.pos.line}:{m.pos.column}"), ("data", data)]
  let j := Json.mkObj (if kind.isAnonymous then fields else fields ++ [("kind", toJson kind.toString)])
  return (j, data.length)

/-- What the metering keeps: the commands, the messages rendered so far
    (every error up to `maxShown`, the first `maxShown` others), and the
    counts. -/
structure Meter where
  rows : Array Row := #[]
  errors : Array Json := #[]
  others : Array Json := #[]
  errorCount : Nat := 0
  total : Nat := 0
  chars : Nat := 0

/-- Count the messages of one command and render those `acc` keeps; return
    the rendered ones too. -/
def Meter.add (acc : Meter) (found : List Message) : IO (Meter × Array Json) := do
  let mut acc := acc
  let mut rendered := #[]
  for m in found do
    acc := { acc with total := acc.total + 1 }
    if m.severity == .error then
      acc := { acc with errorCount := acc.errorCount + 1 }
      if acc.errors.size < maxShown then
        let (j, n) ← messageJson m acc.chars
        acc := { acc with errors := acc.errors.push j, chars := acc.chars + n }
        rendered := rendered.push j
    else if acc.others.size < maxShown then
      let (j, n) ← messageJson m acc.chars
      acc := { acc with others := acc.others.push j, chars := acc.chars + n }
      rendered := rendered.push j
  return (acc, rendered)

/-- Append one JSON line to the progress file, if any, and flush it. -/
def progress (h? : Option IO.FS.Handle) (j : Json) : IO Unit := do
  if let some h := h? then
    h.putStrLn j.compress
    h.flush

/-- Parse and elaborate every remaining command, metering each one and
    keeping its messages (`elabCommandTopLevel` empties the log first). -/
partial def meter (input : String) (h? : Option IO.FS.Handle) (acc : Meter) :
    FrontendM Meter := do
  updateCmdPos
  let cmdState ← getCommandState
  let scope := cmdState.scopes.head!
  let pmctx := { env := cmdState.env, options := scope.opts,
                 currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (stx, parserState, parsed) :=
    Parser.parseCommand (← getInputContext) pmctx (← getParserState) {}
  setParserState parserState
  modify fun s => { s with commands := s.commands.push stx }
  let fileMap := (← read).inputCtx.fileMap
  let terminal := Parser.isTerminalCommand stx
  let line? : Option Nat :=
    if terminal then none else stx.getPos?.map fun p => (fileMap.toPosition p).line
  if let some line := line? then
    progress h? (Json.mkObj [("start", line), ("text", headline input stx)])
  let start ← IO.getNumHeartbeats
  elabCommandAtFrontend stx
  let spent := (← IO.getNumHeartbeats) - start
  let found := parsed.toList ++ (← getCommandState).messages.toList
  let (acc, rendered) ← acc.add found
  let row : Option Row := line?.map fun line =>
    { line, text := headline input stx, heartbeats := spent / 1000 }
  let acc := match row with
    | some r => { acc with rows := acc.rows.push r }
    | none => acc
  progress h? (Json.mkObj [("done", (line?.map toJson).getD Json.null),
    ("heartbeats", toJson (spent / 1000)), ("messages", Json.arr rendered)])
  if terminal then return acc else meter input h? acc

/-- Does `e` mention `sorryAx`? -/
def usesSorry (e : Expr) : Bool := (e.find? (·.isConstOf ``sorryAx)).isSome

/-- The theorems of the main module whose proof uses `sorryAx`: the offered
    statements of a template, with their types pretty-printed. -/
def offeredJson (env : Environment) (fileName : String) : IO Json := do
  let mut out := #[]
  for (n, ci) in env.constants.map₂.toList do
    if let .thmInfo t := ci then
      if usesSorry t.value && !n.isInternal then
        let ctx : Core.Context := { fileName, fileMap := default, options := {} }
        let ty ← try
            pure (toString (← (Meta.MetaM.run' (PrettyPrinter.ppExpr t.type)).toIO' ctx { env }))
          catch _ => pure "<unprintable>"
        out := out.push (n, Json.mkObj [("name", n.toString), ("type", ty),
          ("level_params", toJson (t.levelParams.map toString)),
          ("type_hash", toString (hash t.type))])
  return Json.arr ((out.qsort (fun a b => Name.lt a.1 b.1)).map (·.2))

def usage : String :=
  "usage: lhl-elab FILE --olean OUT.olean --json OUT.json [--module NAME] [--template] " ++
  "[--progress P.jsonl]"

unsafe def main (args : List String) : IO UInt32 := do
  let .ok a := Args.parse ["--template"] args | IO.eprintln usage; return 2
  let some (file : String) := a.positional[0]? | IO.eprintln usage; return 2
  let some oleanPath := a.get? "--olean" | IO.eprintln usage; return 2
  let some jsonPath := a.get? "--json" | IO.eprintln usage; return 2
  let mainModule := (a.get? "--module").getD "Task" |>.toName
  removeIfExists oleanPath
  removeIfExists jsonPath
  let t0 ← IO.monoMsNow
  let input ← IO.FS.readFile file
  initSearchPath (← findSysroot)
  enableInitializersExecution
  -- before `processHeader`: the environment copies the builtin delaborators
  unless a.has "--template" do registerNameDelabs
  let h? ← (a.get? "--progress").mapM fun p => IO.FS.Handle.mk p .write
  let opts := Elab.async.set {} false
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let headerStart ← IO.getNumHeartbeats
  let (env, messages) ← processHeader header opts messages inputCtx (mainModule := mainModule)
  let headerCost := ((← IO.getNumHeartbeats) - headerStart) / 1000
  let env := env.setMainModule mainModule
  let state : Frontend.State :=
    { commandState := Command.mkState env {} opts, parserState, cmdPos := parserState.pos }
  let (acc, rendered) ← ({} : Meter).add messages.toList
  progress h? (Json.mkObj [("done", "header"), ("heartbeats", headerCost),
    ("messages", Json.arr rendered)])
  let (acc, state) ← (meter input h? acc { inputCtx }).run state
  let env := state.commandState.env
  -- user code may have written to the output paths while it ran
  removeIfExists oleanPath
  let ok := acc.errorCount == 0
  if ok then writeModule env oleanPath
  let rows := acc.rows
  let total : Nat := rows.foldl (fun s r => s + r.heartbeats) 0
  let maxDecl : Nat := rows.foldl (fun s r => max s r.heartbeats) 0
  let shown := acc.errors ++ acc.others.extract 0 (maxShown - acc.errors.size)
  let mut fields : List (String × Json) := [
    ("ok", ok), ("file", file), ("module", mainModule.toString),
    ("errors", acc.errorCount), ("messages", Json.arr shown),
    ("messages_dropped", acc.total - shown.size),
    ("heartbeats", Json.mkObj [("total", total), ("max_decl", maxDecl), ("header", headerCost),
      ("commands", Json.arr (rows.map fun r => Json.mkObj
        [("line", r.line), ("text", r.text), ("heartbeats", r.heartbeats)]))]),
    ("elab_ms", (← IO.monoMsNow) - t0)]
  if a.has "--template" then
    fields := fields ++ [("offered", ← offeredJson env file)]
  writeJson jsonPath (Json.mkObj fields)
  return if ok then 0 else 1
