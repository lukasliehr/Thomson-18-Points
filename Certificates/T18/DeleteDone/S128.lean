import T18.DeleteJoin
import T18.DeleteSeg.S128
import T18.DeleteFall.S128.C000
import T18.DeleteHeavy.S128.R262249
import T18.DeleteFall.S128.C002

/-! The deferred roots of forest segment 128 are solved: 3 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S128
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S128.todo =
    (Fall.S128.C000.current ++
    ([0x695c31a022140540a00faa805809a100b800d28] ++
    Fall.S128.C002.current)) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S128.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S128.C000.done
    (app Heavy.R262249.done
    Fall.S128.C002.done))

#print axioms completed
end Thomson18.Deletion.Images.Final.S128
