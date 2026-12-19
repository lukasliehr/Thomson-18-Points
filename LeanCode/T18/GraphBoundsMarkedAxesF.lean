import T18.GraphBoundsMarkedShared
import T18.GraphBoundsMarkedDataF

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
set_option Elab.async false

namespace P16

theorem upperPanelValid : Good E16.patch 16 :=
  good (r := 16) (m := E16.model) (g := E16.proofs) E16.model_ok E16.patch_ok
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs E16.model lowerPanel lowerPanelProofs = true :=
  reuse (m := E16.model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 16 :=
  good (r := 16) (m := E16.model) (g := lowerPanelProofs) E16.model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem accepted : Ready trial 16 := by
  refine ⟨upperPanelValid,lowerPanelValid,upperPanelValid,valid16.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid16.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩
#print axioms accepted
end P16

namespace P17

theorem upperPanelValid : Good E17.patch 17 :=
  good (r := 17) (m := E17.model) (g := E17.proofs) E17.model_ok E17.patch_ok
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs E17.model lowerPanel lowerPanelProofs = true :=
  reuse (m := E17.model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 17 :=
  good (r := 17) (m := E17.model) (g := lowerPanelProofs) E17.model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem accepted : Ready trial 17 := by
  refine ⟨upperPanelValid,lowerPanelValid,upperPanelValid,valid17.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid17.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩
#print axioms accepted
end P17

namespace P18

theorem upperPanelValid : Good E18.patch 18 :=
  good (r := 18) (m := E18.model) (g := E18.proofs) E18.model_ok E18.patch_ok
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs E18.model lowerPanel lowerPanelProofs = true :=
  reuse (m := E18.model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 18 :=
  good (r := 18) (m := E18.model) (g := lowerPanelProofs) E18.model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem accepted : Ready trial 18 := by
  refine ⟨upperPanelValid,lowerPanelValid,upperPanelValid,valid18.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid18.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩
#print axioms accepted
end P18


end Thomson18.Marked.Special.Exterior
