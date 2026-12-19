import T18.GraphBoundsMarkedShared
import T18.GraphBoundsMarkedDataE

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
set_option Elab.async false

namespace P12

theorem upperPanelValid : Good E12.patch 12 :=
  good (r := 12) (m := E12.model) (g := E12.proofs) E12.model_ok E12.patch_ok
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs E12.model lowerPanel lowerPanelProofs = true :=
  reuse (m := E12.model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 12 :=
  good (r := 12) (m := E12.model) (g := lowerPanelProofs) E12.model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem accepted : Ready trial 12 := by
  refine ⟨upperPanelValid,lowerPanelValid,upperPanelValid,valid12.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid12.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩
#print axioms accepted
end P12

namespace P13

theorem upperPanelValid : Good E13.patch 13 :=
  good (r := 13) (m := E13.model) (g := E13.proofs) E13.model_ok E13.patch_ok
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs E13.model lowerPanel lowerPanelProofs = true :=
  reuse (m := E13.model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 13 :=
  good (r := 13) (m := E13.model) (g := lowerPanelProofs) E13.model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem accepted : Ready trial 13 := by
  refine ⟨upperPanelValid,lowerPanelValid,upperPanelValid,valid13.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid13.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩
#print axioms accepted
end P13

namespace P14

theorem upperPanelValid : Good E14.patch 14 :=
  good (r := 14) (m := E14.model) (g := E14.proofs) E14.model_ok E14.patch_ok
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs E14.model lowerPanel lowerPanelProofs = true :=
  reuse (m := E14.model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 14 :=
  good (r := 14) (m := E14.model) (g := lowerPanelProofs) E14.model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem accepted : Ready trial 14 := by
  refine ⟨upperPanelValid,lowerPanelValid,upperPanelValid,valid14.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid14.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩
#print axioms accepted
end P14

namespace P15

theorem upperPanelValid : Good E15.patch 15 :=
  good (r := 15) (m := E15.model) (g := E15.proofs) E15.model_ok E15.patch_ok
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs E15.model lowerPanel lowerPanelProofs = true :=
  reuse (m := E15.model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 15 :=
  good (r := 15) (m := E15.model) (g := lowerPanelProofs) E15.model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem accepted : Ready trial 15 := by
  refine ⟨upperPanelValid,lowerPanelValid,upperPanelValid,valid15.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid15.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩
#print axioms accepted
end P15


end Thomson18.Marked.Special.Exterior
