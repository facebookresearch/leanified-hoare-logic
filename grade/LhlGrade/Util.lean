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
  Shared helpers of `lhl-elab` and `lhl-check` (docs/PROTOCOL.md §3):
  command-line flags, JSON output, module closures.
-/
import Lean

open Lean

namespace LhlGrade

/-- Command-line arguments: `--flag value` pairs, bare `--switch`es, and
    positional arguments. -/
structure Args where
  flags : Std.HashMap String String := {}
  switches : Std.HashSet String := {}
  positional : Array String := #[]

/-- Parse `args`; `switches` lists the flags that take no value. -/
def Args.parse (switches : List String) (args : List String) : Except String Args :=
  go args {}
where
  go : List String → Args → Except String Args
    | [], acc => .ok acc
    | a :: rest, acc =>
      if a.startsWith "--" then
        if switches.contains a then go rest { acc with switches := acc.switches.insert a }
        else match rest with
          | v :: rest' => go rest' { acc with flags := acc.flags.insert a v }
          | [] => .error s!"flag {a} needs a value"
      else go rest { acc with positional := acc.positional.push a }

def Args.get? (a : Args) (flag : String) : Option String := a.flags[flag]?

def Args.has (a : Args) (switch : String) : Bool := a.switches.contains switch

/-- Write `j` to `path`, replacing any previous content. -/
def writeJson (path : System.FilePath) (j : Json) : IO Unit :=
  IO.FS.writeFile path (j.pretty ++ "\n")

/-- Remove `path` if it exists. -/
def removeIfExists (path : System.FilePath) : IO Unit := do
  if ← path.pathExists then IO.FS.removeFile path

/-- Cut `s` to at most `n` characters. -/
def cut (s : String) (n : Nat) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ "…"

/-- The modules an environment imports, with their direct imports. -/
def importGraph (env : Environment) : Std.HashMap Name (Array Name) := Id.run do
  let mut g := {}
  for h : i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    let imps := env.header.moduleData[i]!.imports.map (·.module)
    g := g.insert m imps
  return g

/-- The import closure of `roots` in `graph` (the roots included). -/
partial def closureOf (graph : Std.HashMap Name (Array Name)) (roots : Array Name) :
    Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  while h : todo.size > 0 do
    let m := todo.back
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    for i in graph.getD m #[] do todo := todo.push i
  return seen

/-- Sorted list of names, for stable output. -/
def sortNames (ns : Array Name) : Array Name := ns.qsort Name.lt

def namesJson (ns : Array Name) : Json := Json.arr (sortNames ns |>.map (toJson ·.toString))

end LhlGrade
