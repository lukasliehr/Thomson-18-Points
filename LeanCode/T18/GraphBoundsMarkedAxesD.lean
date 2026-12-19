import T18.GraphBoundsMarkedShared
import T18.GraphBoundsMarkedDataD

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
set_option Elab.async false

namespace P8

theorem upperPanelValid : Good E8.patch 8 :=
  good (r := 8) (m := E8.model) (g := E8.proofs) E8.model_ok E8.patch_ok
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs E8.model lowerPanel lowerPanelProofs = true :=
  reuse (m := E8.model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 8 :=
  good (r := 8) (m := E8.model) (g := lowerPanelProofs) E8.model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem accepted : Ready trial 8 := by
  refine ⟨upperPanelValid,lowerPanelValid,upperPanelValid,valid8.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid8.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩
#print axioms accepted
end P8

namespace P9

theorem upperPanelValid : Good E9.patch 9 :=
  good (r := 9) (m := E9.model) (g := E9.proofs) E9.model_ok E9.patch_ok
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs E9.model lowerPanel lowerPanelProofs = true :=
  reuse (m := E9.model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 9 :=
  good (r := 9) (m := E9.model) (g := lowerPanelProofs) E9.model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem accepted : Ready trial 9 := by
  refine ⟨upperPanelValid,lowerPanelValid,upperPanelValid,valid9.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid9.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩
#print axioms accepted
end P9

namespace P10

theorem upperPanelValid : Good E10.patch 10 :=
  good (r := 10) (m := E10.model) (g := E10.proofs) E10.model_ok E10.patch_ok
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs E10.model lowerPanel lowerPanelProofs = true :=
  reuse (m := E10.model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 10 :=
  good (r := 10) (m := E10.model) (g := lowerPanelProofs) E10.model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem accepted : Ready trial 10 := by
  refine ⟨upperPanelValid,lowerPanelValid,upperPanelValid,valid10.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid10.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩
#print axioms accepted
end P10

namespace P11

theorem upperPanelValid : Good E11.patch 11 :=
  good (r := 11) (m := E11.model) (g := E11.proofs) E11.model_ok E11.patch_ok
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs E11.model lowerPanel lowerPanelProofs = true :=
  reuse (m := E11.model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 11 :=
  good (r := 11) (m := E11.model) (g := lowerPanelProofs) E11.model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem accepted : Ready trial 11 := by
  refine ⟨upperPanelValid,lowerPanelValid,upperPanelValid,valid11.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid11.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩
#print axioms accepted
end P11


end Thomson18.Marked.Special.Exterior
