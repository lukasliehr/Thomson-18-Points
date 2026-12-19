import T18.AnchorsCap
import T18.AnchorsReflCapData
import T18.AnchorsReflHorner
import T18.AnchorsMatchK2

namespace Thomson18.Anchors
open Refl
set_option maxRecDepth 100000
set_option Elab.async false

theorem cap2.core (r s t : ℝ) :
    ev (coreP cap2.ratData vT) r s t = ev (horner vT cap2.slices) r s t :=
  core_of_layers r s t cap2.lits cap2.slices rfl cap2.layers cap2.asm

theorem match2 : Matches cap2.cert (760/1000) num2 Band2.terms := by
  refine ⟨(scale2 : ℚ), by norm_num [scale2], fun r s t => ?_⟩
  have h := ev_isZero r s t match2_check
  rw [ev_add, ev_sortMons, ev_smul, raw_of_core r s t cap2.ratFits
    cap2.slices cap2.slices_flat cap2.core, ev_vT] at h
  have e : (((19/25) : ℚ) : ℝ) = 760/1000 := by norm_num
  have e2 : (((72168783648703/50000000000000) : ℚ) : ℝ) = num2 := by norm_num [num2]
  rw [e, e2] at h
  push_cast at h
  linarith

#print axioms match2
end Thomson18.Anchors
