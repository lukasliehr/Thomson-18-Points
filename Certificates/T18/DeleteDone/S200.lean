import T18.DeleteJoin
import T18.DeleteSeg.S200
import T18.DeleteFall.S200.C000
import T18.DeleteHeavy.S200.R411216
import T18.DeleteFall.S200.C002

/-! The deferred roots of forest segment 200 are solved: 3 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S200
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S200.todo =
    (Fall.S200.C000.current ++
    ([0x495c10a028150500e9512a8c848558085119408] ++
    Fall.S200.C002.current)) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S200.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S200.C000.done
    (app Heavy.R411216.done
    Fall.S200.C002.done))

#print axioms completed
end Thomson18.Deletion.Images.Final.S200
