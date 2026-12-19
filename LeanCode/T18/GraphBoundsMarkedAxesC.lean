import T18.GraphBoundsMarkedShared
import T18.GraphBoundsMarkedDataC

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
set_option Elab.async false

namespace P3

theorem model_ok : model.test e3 = true := by decide +kernel
theorem upperPanelOK : Patch.signs model upperPanel upperPanelProofs = true :=
  reuse (m := model) (p := upperPanel) (g := upperPanelProofs) (by decide +kernel) upperShared
theorem upperPanelValid : Good upperPanel 3 :=
  good (r := 3) (m := model) (g := upperPanelProofs) model_ok upperPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs model lowerPanel lowerPanelProofs = true :=
  reuse (m := model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 3 :=
  good (r := 3) (m := model) (g := lowerPanelProofs) model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem upperCost : trial.upperOK e3 cap = true := by decide +kernel
theorem accepted : Ready trial 3 :=
  ready (p := trial) (r := 3) (g := cap) lowerPanelValid lowerPanelValid upperPanelValid upperCost
#print axioms accepted
end P3

namespace P4

theorem model_ok : model.test e4 = true := by decide +kernel
theorem upperPanelOK : Patch.signs model upperPanel upperPanelProofs = true :=
  reuse (m := model) (p := upperPanel) (g := upperPanelProofs) (by decide +kernel) upperShared
theorem upperPanelValid : Good upperPanel 4 :=
  good (r := 4) (m := model) (g := upperPanelProofs) model_ok upperPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs model lowerPanel lowerPanelProofs = true :=
  reuse (m := model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 4 :=
  good (r := 4) (m := model) (g := lowerPanelProofs) model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem upperCost : trial.upperOK e4 cap = true := by decide +kernel
theorem accepted : Ready trial 4 :=
  ready (p := trial) (r := 4) (g := cap) lowerPanelValid lowerPanelValid upperPanelValid upperCost
#print axioms accepted
end P4


end Thomson18.Marked.Special.Exterior
