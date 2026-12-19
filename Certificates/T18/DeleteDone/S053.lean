import T18.DeleteJoin
import T18.DeleteSeg.S053
import T18.DeleteFall.S053.C000
import T18.DeleteHeavy.S053.R110514
import T18.DeleteFall.S053.C002

/-! The deferred roots of forest segment 53 are solved: 3 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S053
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S053.todo =
    (Fall.S053.C000.current ++
    ([0x615c31a022140540800e00eb80755013c000f88] ++
    Fall.S053.C002.current)) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S053.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S053.C000.done
    (app Heavy.R110514.done
    Fall.S053.C002.done))

#print axioms completed
end Thomson18.Deletion.Images.Final.S053
