set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem bvT_add (w : Nat) (a b : Int) : BV.binaryTotal w .add a b = (a + b) % 2 ^ w := by
  simp [BV.binaryTotal, Lib.bvBinop_add]

theorem bvN_def (w : Nat) (v : Int) : BV.norm w v = v % 2 ^ w := Lib.val_ofVal

theorem decoderPushByte_wp : ProcWp CT DecoderPushByte.contract PT "decoder_push_byte" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [DecoderPushByte.contract, VoidSpec.toContract, DecoderPushByte.spec, void_pre] at hpre ⊢
  split at hpre
  · rename_i hsd buf bufSize outputSize byte
    obtain ⟨⟨ho0, -, hofit⟩, hc0, ⟨hb0, -, hbfit⟩⟩ := hpre
    simp only [cell, List.getD_eq_getElem?_getD] at hc0 hb0 hbfit
    simp only [decoder_push_byte, decoder_push_byteBody]
    wp_vc
    simp only [memory, Int.toNat_one] at *
    refine ⟨⟨ho0, by omega⟩, ho0, by omega, hb0, by omega, ?_⟩
    simp only [withMemory, Globals.putArr, emitByte, bvT_add, bvN_def, memory]
    rfl
  · exact hpre.elim

end HS

theorem heatshrink_decoder_push_byte_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.DecoderPushByte.contract Heatshrink.Specs.library.table "decoder_push_byte" :=
  HS.decoderPushByte_wp
