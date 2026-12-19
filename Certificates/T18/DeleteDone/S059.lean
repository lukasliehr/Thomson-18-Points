import T18.DeleteJoin
import T18.DeleteSeg.S059
import T18.DeleteFall.S059.C000
import T18.DeleteHeavy.S059.R121576
import T18.DeleteFall.S059.C002
import T18.DeleteHeavy.S059.R122848
import T18.DeleteFall.S059.C004

/-! The deferred roots of forest segment 59 are solved: 5 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S059
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S059.todo =
    (Fall.S059.C000.current ++
    ([0x69d450a021140540800e00f45432a80aa818588] ++
    (Fall.S059.C002.current ++
    ([0x69d4502022140540840e00f45432a01aa815580] ++
    Fall.S059.C004.current)))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S059.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S059.C000.done
    (app Heavy.R121576.done
    (app Fall.S059.C002.done
    (app Heavy.R122848.done
    Fall.S059.C004.done))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S059
