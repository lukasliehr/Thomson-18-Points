import T18.DeleteJoin
import T18.DeleteSeg.S205
import T18.DeleteFall.S205.C000
import T18.DeleteHeavy.S205.R420380
import T18.DeleteFall.S205.C002

/-! The deferred roots of forest segment 205 are solved: 3 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S205
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S205.todo =
    (Fall.S205.C000.current ++
    ([0x691c11a82a1080004036033d502d1002b911780] ++
    Fall.S205.C002.current)) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S205.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S205.C000.done
    (app Heavy.R420380.done
    Fall.S205.C002.done))

#print axioms completed
end Thomson18.Deletion.Images.Final.S205
