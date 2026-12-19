import T18.GraphBoundsMarkedShared
import T18.GraphBoundsMarkedDataB

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
set_option Elab.async false

namespace P0

theorem model_ok : model.test e0 = true := by decide +kernel
theorem upperPanelOK : Patch.signs model upperPanel upperPanelProofs = true :=
  reuse (m := model) (p := upperPanel) (g := upperPanelProofs) (by decide +kernel) upperShared
theorem upperPanelValid : Good upperPanel 0 :=
  good (r := 0) (m := model) (g := upperPanelProofs) model_ok upperPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs model lowerPanel lowerPanelProofs = true :=
  reuse (m := model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 0 :=
  good (r := 0) (m := model) (g := lowerPanelProofs) model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem upperCost : trial.upperOK e0 cap = true := by decide +kernel
theorem accepted : Ready trial 0 :=
  ready (p := trial) (r := 0) (g := cap) lowerPanelValid lowerPanelValid upperPanelValid upperCost
#print axioms accepted
end P0

namespace P1

theorem model_ok : model.test e1 = true := by decide +kernel
theorem upperPanelOK : Patch.signs model upperPanel upperPanelProofs = true :=
  reuse (m := model) (p := upperPanel) (g := upperPanelProofs) (by decide +kernel) upperShared
theorem upperPanelValid : Good upperPanel 1 :=
  good (r := 1) (m := model) (g := upperPanelProofs) model_ok upperPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs model lowerPanel lowerPanelProofs = true :=
  reuse (m := model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 1 :=
  good (r := 1) (m := model) (g := lowerPanelProofs) model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem upperCost : trial.upperOK e1 cap = true := by decide +kernel
theorem accepted : Ready trial 1 :=
  ready (p := trial) (r := 1) (g := cap) lowerPanelValid lowerPanelValid upperPanelValid upperCost
#print axioms accepted
end P1

namespace P2

theorem model_ok : model.test e2 = true := by decide +kernel
theorem upperPanelOK : Patch.signs model upperPanel upperPanelProofs = true :=
  reuse (m := model) (p := upperPanel) (g := upperPanelProofs) (by decide +kernel) upperShared
theorem upperPanelValid : Good upperPanel 2 :=
  good (r := 2) (m := model) (g := upperPanelProofs) model_ok upperPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem lowerPanelOK : Patch.signs model lowerPanel lowerPanelProofs = true :=
  reuse (m := model) (p := lowerPanel) (g := lowerPanelProofs) (by decide +kernel) lowerShared
theorem lowerPanelValid : Good lowerPanel 2 :=
  good (r := 2) (m := model) (g := lowerPanelProofs) model_ok lowerPanelOK
    (by unfold Cache.patchOK; decide +kernel)

theorem upperCost : trial.upperOK e2 cap = true := by decide +kernel
theorem accepted : Ready trial 2 :=
  ready (p := trial) (r := 2) (g := cap) lowerPanelValid lowerPanelValid upperPanelValid upperCost
#print axioms accepted
end P2


end Thomson18.Marked.Special.Exterior
