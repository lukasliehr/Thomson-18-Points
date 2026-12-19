import T18.DeleteJoin
import T18.DeleteSeg.S122
import T18.DeleteFall.S122.C000
import T18.DeleteHeavy.S122.R251897
import T18.DeleteFall.S122.C002

/-! The deferred roots of forest segment 122 are solved: 3 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S122
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S122.todo =
    (Fall.S122.C000.current ++
    ([0x69dc312022140540a00eaa82d002c101e100788] ++
    Fall.S122.C002.current)) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S122.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S122.C000.done
    (app Heavy.R251897.done
    Fall.S122.C002.done))

#print axioms completed
end Thomson18.Deletion.Images.Final.S122
