import T18.GraphBoundsMarkedShared
import T18.GraphBoundsMarkedDataA

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
set_option Elab.async false

namespace P5

theorem model_ok : model.test e5 = true := by decide +kernel
theorem upperPanelOK : Patch.signs model upperPanel upperPanelProofs = true :=
  reuse (m := model) (p := upperPanel) (g := upperPanelProofs) (by decide +kernel) upperShared
theorem upperPanelValid : Good upperPanel 5 :=
  good (r := 5) (m := model) (g := upperPanelProofs) model_ok upperPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs model lowerPanel lowerPanelProofs = true :=
  reuse (m := model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 5 :=
  good (r := 5) (m := model) (g := lowerPanelProofs) model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem upperCost : trial.upperOK e5 cap = true := by decide +kernel
theorem accepted : Ready trial 5 :=
  ready (p := trial) (r := 5) (g := cap) upperPanelValid lowerPanelValid upperPanelValid upperCost
#print axioms accepted
end P5

namespace P6

theorem model_ok : model.test e6 = true := by decide +kernel
theorem upperPanelOK : Patch.signs model upperPanel upperPanelProofs = true :=
  reuse (m := model) (p := upperPanel) (g := upperPanelProofs) (by decide +kernel) upperShared
theorem upperPanelValid : Good upperPanel 6 :=
  good (r := 6) (m := model) (g := upperPanelProofs) model_ok upperPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs model lowerPanel lowerPanelProofs = true :=
  reuse (m := model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 6 :=
  good (r := 6) (m := model) (g := lowerPanelProofs) model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem upperCost : trial.upperOK e6 cap = true := by decide +kernel
theorem accepted : Ready trial 6 :=
  ready (p := trial) (r := 6) (g := cap) upperPanelValid lowerPanelValid upperPanelValid upperCost
#print axioms accepted
end P6

namespace P7

theorem model_ok : model.test e7 = true := by decide +kernel
theorem upperPanelOK : Patch.signs model upperPanel upperPanelProofs = true :=
  reuse (m := model) (p := upperPanel) (g := upperPanelProofs) (by decide +kernel) upperShared
theorem upperPanelValid : Good upperPanel 7 :=
  good (r := 7) (m := model) (g := upperPanelProofs) model_ok upperPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs model lowerPanel lowerPanelProofs = true :=
  reuse (m := model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 7 :=
  good (r := 7) (m := model) (g := lowerPanelProofs) model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem upperCost : trial.upperOK e7 cap = true := by decide +kernel
theorem accepted : Ready trial 7 :=
  ready (p := trial) (r := 7) (g := cap) upperPanelValid lowerPanelValid upperPanelValid upperCost
#print axioms accepted
end P7


end Thomson18.Marked.Special.Exterior
