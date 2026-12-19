import T18.DeleteJoin
import T18.DeleteSeg.S087
import T18.DeleteFall.S087.C000
import T18.DeleteHeavy.S087.R179071
import T18.DeleteFall.S087.C002
import T18.DeleteHeavy.S087.R180179
import T18.DeleteFall.S087.C004

/-! The deferred roots of forest segment 87 are solved: 5 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S087
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S087.todo =
    (Fall.S087.C000.current ++
    ([0x495c11a021140540a00e82842a37421a5802a88] ++
    (Fall.S087.C002.current ++
    ([0x69d430a021140540a00e8280aa32092a8412f80] ++
    Fall.S087.C004.current)))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S087.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S087.C000.done
    (app Heavy.R179071.done
    (app Fall.S087.C002.done
    (app Heavy.R180179.done
    Fall.S087.C004.done))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S087
