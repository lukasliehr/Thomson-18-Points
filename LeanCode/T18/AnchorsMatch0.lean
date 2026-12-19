import T18.AnchorsCap
import T18.AnchorsReflCapData
import T18.AnchorsReflHorner
import T18.AnchorsMatchK0

namespace Thomson18.Anchors
open Refl
set_option maxRecDepth 100000
set_option Elab.async false

theorem cap0.core (r s t : ℝ) :
    ev (coreP cap0.ratData vT) r s t = ev (horner vT cap0.slices) r s t :=
  core_of_layers r s t cap0.lits cap0.slices rfl cap0.layers cap0.asm

theorem match0 : Matches cap0.cert (805/1000) num0 Band0.terms := by
  refine ⟨(scale0 : ℚ), by norm_num [scale0], fun r s t => ?_⟩
  have h := ev_isZero r s t match0_check
  rw [ev_add, ev_sortMons, ev_smul, raw_of_core r s t cap0.ratFits
    cap0.slices cap0.slices_flat cap0.core, ev_vT] at h
  have e : (((161/200) : ℚ) : ℝ) = 805/1000 := by norm_num
  have e2 : (((160128153805087/100000000000000) : ℚ) : ℝ) = num0 := by norm_num [num0]
  rw [e, e2] at h
  push_cast at h
  linarith

#print axioms match0
end Thomson18.Anchors
