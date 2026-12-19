import T18.DeleteJoin
import T18.DeleteSeg.S030
import T18.DeleteFall.S030.C000
import T18.DeleteHeavy.S030.R62702
import T18.DeleteFall.S030.C002
import T18.DeleteHeavy.S030.R62778
import T18.DeleteFall.S030.C004

/-! The deferred roots of forest segment 30 are solved: 5 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S030
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S030.todo =
    (Fall.S030.C000.current ++
    ([0x495470a320110540a80a0069a808f02a52007d0] ++
    (Fall.S030.C002.current ++
    ([0x4954702320110540a80a0069a80ad02a52017d0] ++
    Fall.S030.C004.current)))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S030.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S030.C000.done
    (app Heavy.R62702.done
    (app Fall.S030.C002.done
    (app Heavy.R62778.done
    Fall.S030.C004.done))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S030
