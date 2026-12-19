import T18.DeleteJoin
import T18.DeleteSeg.S136
import T18.DeleteFall.S136.C000
import T18.DeleteHeavy.S136.R280347

/-! The deferred roots of forest segment 136 are solved: 2 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S136
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S136.todo =
    (Fall.S136.C000.current ++
    [0x4954302122150540a00d2a8c04b2a100f815c08]) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S136.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S136.C000.done
    Heavy.R280347.done)

#print axioms completed
end Thomson18.Deletion.Images.Final.S136
