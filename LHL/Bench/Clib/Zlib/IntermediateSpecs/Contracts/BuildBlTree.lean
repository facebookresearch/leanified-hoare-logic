-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BuildBlTree
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BuildTree
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenCodes
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `build_bl_tree`: contract

The contract of `BuildBlTree`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildBlTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr] => Ready state statePtr ∧ LiteralScanHasNonzero state statePtr
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr] => GenBitlen.MemoryFrame state final ∧
        GenBitlen.UnchangedOutside state final (MayWrite state statePtr) ∧
        BuildBlTree.EmissionTreeReady (afterScans state statePtr) final
          (statePtr + DeflateState.blTree) (statePtr + DeflateState.blDesc)
          19 7 ∧
        GenBitlen.AllLengthsBounded final (statePtr + DeflateState.blTree)
          (PutByte.cell final (statePtr + DeflateState.blDesc + 1)) 7 ∧
        DynamicTreeRawLengthsPreserved state final statePtr ∧
        GenBitlen.ArenaReady final ∧ GenBitlen.StaticImagePreserved state final ∧
        HighestBitLengthRank final statePtr result ∧
        GenCodes.CodesFitLengths final (statePtr + DeflateState.blTree)
          (PutByte.cell final (statePtr + DeflateState.blDesc + 1)) ∧
        GenCodes.PrefixFreeCodes final (statePtr + DeflateState.blTree)
          (PutByte.cell final (statePtr + DeflateState.blDesc + 1)) ∧
        BuildTree.CanonicalCodes final final (statePtr + DeflateState.blTree)
          (PutByte.cell final (statePtr + DeflateState.blDesc + 1)) ∧
        GenBitlen.KraftCompatible final (statePtr + DeflateState.blTree)
          (PutByte.cell final (statePtr + DeflateState.blDesc + 1))
          (statePtr + DeflateState.blCount) ∧
        (GenBitlen.RawFrequenciesNormalized (afterScans state statePtr)
            (statePtr + DeflateState.blTree) 18 →
          CostAccounting state final statePtr result) ∧
        3 ≤ result ∧
        GenBitlen.AllLengthsBounded final
          (statePtr + DeflateState.blTree) 18 7 ∧
        BuildTree.SuffixLengthsZero final
          (statePtr + DeflateState.blTree) (statePtr + DeflateState.blDesc) 19 ∧
        DynamicTreeCodesPreserved state final statePtr ∧
        BuildTree.RawCodesNormalized final (statePtr + DeflateState.blTree)
          (PutByte.cell final (statePtr + DeflateState.blDesc + 1))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildBlTree
end
