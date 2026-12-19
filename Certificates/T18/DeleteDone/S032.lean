import T18.DeleteJoin
import T18.DeleteSeg.S032
import T18.DeleteFall.S032.C000
import T18.DeleteHeavy.S032.R66738
import T18.DeleteFall.S032.C002

/-! The deferred roots of forest segment 32 are solved: 3 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S032
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S032.todo =
    (Fall.S032.C000.current ++
    ([0x495410a020110540a80a0069e80de022f200fd0] ++
    Fall.S032.C002.current)) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S032.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S032.C000.done
    (app Heavy.R66738.done
    Fall.S032.C002.done))

#print axioms completed
end Thomson18.Deletion.Images.Final.S032
