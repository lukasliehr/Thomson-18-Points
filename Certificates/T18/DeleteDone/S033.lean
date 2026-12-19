import T18.DeleteJoin
import T18.DeleteSeg.S033
import T18.DeleteFall.S033.C000
import T18.DeleteHeavy.S033.R69334
import T18.DeleteFall.S033.C002

/-! The deferred roots of forest segment 33 are solved: 3 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S033
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S033.todo =
    (Fall.S033.C000.current ++
    ([0x4954302122110540a80a006ca8355115a0017c8] ++
    Fall.S033.C002.current)) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S033.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S033.C000.done
    (app Heavy.R69334.done
    Fall.S033.C002.done))

#print axioms completed
end Thomson18.Deletion.Images.Final.S033
