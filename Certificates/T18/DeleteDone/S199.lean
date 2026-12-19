import T18.DeleteJoin
import T18.DeleteSeg.S199
import T18.DeleteFall.S199.C000
import T18.DeleteHeavy.S199.R408995
import T18.DeleteFall.S199.C002
import T18.DeleteHeavy.S199.R409266
import T18.DeleteFall.S199.C004

/-! The deferred roots of forest segment 199 are solved: 5 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S199
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S199.todo =
    (Fall.S199.C000.current ++
    ([0x495410a229150520e85138008092c51ab002870] ++
    (Fall.S199.C002.current ++
    ([0x491411a229150120e851380b06115027840a230] ++
    Fall.S199.C004.current)))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S199.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S199.C000.done
    (app Heavy.R408995.done
    (app Fall.S199.C002.done
    (app Heavy.R409266.done
    Fall.S199.C004.done))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S199
