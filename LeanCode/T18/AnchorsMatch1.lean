import T18.AnchorsCap
import T18.AnchorsReflCapData
import T18.AnchorsReflHorner
import T18.AnchorsMatchK1

namespace Thomson18.Anchors
open Refl
set_option maxRecDepth 100000
set_option Elab.async false

theorem cap1.core (r s t : ℝ) :
    ev (coreP cap1.ratData vT) r s t = ev (horner vT cap1.slices) r s t :=
  core_of_layers r s t cap1.lits cap1.slices rfl cap1.layers cap1.asm

theorem match1 : Matches cap1.cert (780/1000) num1 Band1.terms := by
  refine ⟨(scale1 : ℚ), by norm_num [scale1], fun r s t => ?_⟩
  have h := ev_isZero r s t match1_check
  rw [ev_add, ev_sortMons, ev_smul, raw_of_core r s t cap1.ratFits
    cap1.slices cap1.slices_flat cap1.core, ev_vT] at h
  have e : (((39/50) : ℚ) : ℝ) = 780/1000 := by norm_num
  have e2 : (((150755672288881/100000000000000) : ℚ) : ℝ) = num1 := by norm_num [num1]
  rw [e, e2] at h
  push_cast at h
  linarith

#print axioms match1
end Thomson18.Anchors
