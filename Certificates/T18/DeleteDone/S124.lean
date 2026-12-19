import T18.DeleteJoin
import T18.DeleteSeg.S124
import T18.DeleteFall.S124.C000
import T18.DeleteHeavy.S124.R255296
import T18.DeleteFall.S124.C002

/-! The deferred roots of forest segment 124 are solved: 3 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S124
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S124.todo =
    (Fall.S124.C000.current ++
    ([0x695430a020140500a00fa09caa09e00aa400f90] ++
    Fall.S124.C002.current)) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S124.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S124.C000.done
    (app Heavy.R255296.done
    Fall.S124.C002.done))

#print axioms completed
end Thomson18.Deletion.Images.Final.S124
