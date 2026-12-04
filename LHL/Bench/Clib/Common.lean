/-
  SPDX-License-Identifier: Apache-2.0

  Vocabulary shared by the clib contracts (definitions only).  Part of
  what a reviewer of a clib statement audits, with `LHL/Core.lean`.

  * `Globals`: the global state a contract reads (the caller's globals,
    the callee's final globals), with `setVar`, `setVars` and `putArr`.
  * `Globals.enter`, `Globals.exit`: Leanified's frame entry and exit,
    over the global state, for the contracts that speak of a callee's
    frame.
  * `ReturnSpec`, `VoidSpec`: a function contract as the C-library
    contracts are written, `pre args γ` and `post args γ result γ'` (or
    `post args γ γ'`), and the `Contract` of `LHL/Core.lean` each one
    stands for (`toContract`): the arguments and the caller's globals are
    the call's `InitialState`; a returning function must leave by
    `retv`, a void one by falling off its end or `ret`.
    `toContractFrame xs` when the contract also names scalars `xs` that
    are not globals: for every value of them, unchanged by the call.
  * `ProgramSpec`: a program's claim over the entry and final globals,
    the `Spec` it stands for (`toSpec`) and `holds` (that is, `Holds`).
  * `BV.norm`, `BV.unary`, `BV.binaryTotal`, `BV.relation`: fixed-width
    operations on values, as the contracts' functional models use them,
    defined through `LHL/Core.lean`'s own `BV.ofVal`, `BvUnOp.apply`,
    `BvBinOp.apply`, `BvCmpOp.apply`, so that a model and the code compute
    with the same operations.

  Imports only `LHL.Core` and `LHL.Notation`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Clib

/-! ## Global states -/

/-- The globals a contract reads: global scalars and global arrays. -/
abbrev Globals := GlobalState

/-- `γ` with the global scalar `x` set to `v`. -/
def Globals.setVar (γ : Globals) (x : GVar) (v : Int) : Globals :=
  { γ with vars := upd γ.vars x v }

/-- `γ` with the scalars `xs` set to the values `vs`, pairwise; extra names
or values are ignored. -/
def Globals.setVars : Globals → List GVar → List Int → Globals
  | γ, x :: xs, v :: vs => (γ.setVar x v).setVars xs vs
  | γ, _, _ => γ

/-- `γ` with the global array `a` replaced by `vs`. -/
def Globals.putArr (γ : Globals) (a : GAVar) (vs : List Int) : Globals :=
  { γ with arrs := upd γ.arrs a vs }

/-- Leanified's `Func.enter` over the global state: `γ` with the
parameters `ps` set to `args` and the locals `ls` to `0`. -/
def Globals.enter (ps ls : List GVar) (γ : Globals) (args : List Int) : Globals :=
  γ.setVars (ps ++ ls) (args ++ List.replicate ls.length 0)

/-- Leanified's `Func.exit` over the global state: `final` with the
parameters `ps` and locals `ls` set back to their values in `caller`. -/
def Globals.exit (ps ls : List GVar) (caller final : Globals) : Globals :=
  final.setVars (ps ++ ls) ((ps ++ ls).map caller.vars)

/-! ## Function contracts -/

/-- The contract of a function returning a value: `pre args γ` on the
argument values and the caller's globals; `post args γ result γ'` relating
them to the returned value and the final globals. -/
structure ReturnSpec where
  pre : List Int → Globals → Prop
  post : List Int → Globals → Int → Globals → Prop

/-- The contract of a void function: `post args γ γ'`. -/
structure VoidSpec where
  pre : List Int → Globals → Prop
  post : List Int → Globals → Globals → Prop

/-- The `Contract` a `ReturnSpec` stands for. -/
def ReturnSpec.toContract (s : ReturnSpec) : Contract :=
  Contract.returning (fun i => s.pre i.2 i.1) (fun i result γ' => s.post i.2 i.1 result γ')

/-- The `Contract` a `VoidSpec` stands for. -/
def VoidSpec.toContract (s : VoidSpec) : Contract :=
  Contract.void (fun i => s.pre i.2 i.1) (fun i γ' => s.post i.2 i.1 γ')

/-- The `Contract` a `ReturnSpec` stands for when its definitions also
name scalars `xs` that are not globals: a caller's locals, which the callee
neither reads nor writes, or the callee's own frame (`Globals.enter`). It
holds for every value `vs` of them, the same before and after the call. -/
def ReturnSpec.toContractFrame (s : ReturnSpec) (xs : List GVar) : Contract :=
  Contract.returning (fun i => ∃ vs : List Int, s.pre i.2 (Globals.setVars i.1 xs vs))
    (fun i result γ' => ∀ vs : List Int, s.pre i.2 (Globals.setVars i.1 xs vs) →
      s.post i.2 (Globals.setVars i.1 xs vs) result (Globals.setVars γ' xs vs))

/-- `ReturnSpec.toContractFrame` for a `VoidSpec`. -/
def VoidSpec.toContractFrame (s : VoidSpec) (xs : List GVar) : Contract :=
  Contract.void (fun i => ∃ vs : List Int, s.pre i.2 (Globals.setVars i.1 xs vs))
    (fun i γ' => ∀ vs : List Int, s.pre i.2 (Globals.setVars i.1 xs vs) →
      s.post i.2 (Globals.setVars i.1 xs vs) (Globals.setVars γ' xs vs))

/-! ## Program claims -/

/-- A claim about a whole program: a precondition on the entry globals, and
a postcondition relating them to the final globals. -/
structure ProgramSpec where
  pre : Globals → Prop
  post : Globals → Globals → Prop

/-- The `Spec` a `ProgramSpec` stands for: `main`'s locals are not read,
and a `ret` out of `main` ends the program like falling off its end. -/
def ProgramSpec.toSpec (s : ProgramSpec) : Spec where
  pre := fun σ => s.pre σ.glob
  post := fun σ e => s.post σ.glob e.state.glob

/-- `s` holds of `prog`: `Holds s.toSpec prog`. -/
def ProgramSpec.holds (s : ProgramSpec) (prog : Program) : Prop :=
  Holds s.toSpec prog

/-! ## Fixed-width operations on values -/

namespace BV

/-- `v` read as an unsigned `w`-bit value: `v mod 2^w`. -/
def norm (w : Nat) (v : Int) : Int := LHL.BV.val (LHL.BV.ofVal w v)

/-- A `w`-bit unary operation on a value. -/
def unary (w : Nat) (op : BvUnOp) (v : Int) : Int := op.apply w v

/-- A `w`-bit operation on values, `0` where it faults (a division or
    remainder by zero). -/
def binaryTotal (w : Nat) (op : BvBinOp) (a b : Int) : Int :=
  match op.apply w a b with
  | .ok v => v
  | .error _ => 0

/-- A `w`-bit comparison on values. -/
def relation (w : Nat) (op : BvCmpOp) (a b : Int) : Bool := op.apply w a b

end BV

end LHL.Bench.Clib
