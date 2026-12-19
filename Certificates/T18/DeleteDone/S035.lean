import T18.DeleteJoin
import T18.DeleteSeg.S035
import T18.DeleteFall.S035.C000
import T18.DeleteHeavy.S035.R71696
import T18.DeleteHeavy.S035.R71701
import T18.DeleteHeavy.S035.R71702
import T18.DeleteFall.S035.C004
import T18.DeleteHeavy.S035.R71909
import T18.DeleteFall.S035.C006
import T18.DeleteHeavy.S035.R71912
import T18.DeleteFall.S035.C008

/-! The deferred roots of forest segment 35 are solved: 9 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S035
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S035.todo =
    (Fall.S035.C000.current ++
    ([0x4954302322110540a80a0069a00af02bc2007d0] ++
    ([0x4954302322110540a80a0069e00ad023c2017d0] ++
    ([0x4954302322110540a80a0069e00af023c2007d0] ++
    (Fall.S035.C004.current ++
    ([0x495430a022110540a80a0069f009f021e2007d0] ++
    (Fall.S035.C006.current ++
    ([0x495430a022110540a80a0069d009f025e2007d0] ++
    Fall.S035.C008.current)))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S035.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S035.C000.done
    (app Heavy.R71696.done
    (app Heavy.R71701.done
    (app Heavy.R71702.done
    (app Fall.S035.C004.done
    (app Heavy.R71909.done
    (app Fall.S035.C006.done
    (app Heavy.R71912.done
    Fall.S035.C008.done))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S035
