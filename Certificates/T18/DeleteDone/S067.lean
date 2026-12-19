import T18.DeleteJoin
import T18.DeleteSeg.S067
import T18.DeleteFall.S067.C000
import T18.DeleteHeavy.S067.R139099
import T18.DeleteFall.S067.C002
import T18.DeleteHeavy.S067.R139174
import T18.DeleteFall.S067.C004

/-! The deferred roots of forest segment 67 are solved: 5 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S067
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S067.todo =
    (Fall.S067.C000.current ++
    ([0x4954312222150540800e00e95032c102f817408] ++
    (Fall.S067.C002.current ++
    ([0x495410a222150540800e00e95032e11b4002f88] ++
    Fall.S067.C004.current)))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S067.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S067.C000.done
    (app Heavy.R139099.done
    (app Fall.S067.C002.done
    (app Heavy.R139174.done
    Fall.S067.C004.done))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S067
