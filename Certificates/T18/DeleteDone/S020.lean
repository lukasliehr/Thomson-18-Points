import T18.DeleteJoin
import T18.DeleteSeg.S020
import T18.DeleteHeavy.S020.R40960
import T18.DeleteFall.S020.C001
import T18.DeleteHeavy.S020.R40963
import T18.DeleteHeavy.S020.R40964
import T18.DeleteFall.S020.C004
import T18.DeleteHeavy.S020.R41008
import T18.DeleteFall.S020.C006
import T18.DeleteHeavy.S020.R41508
import T18.DeleteFall.S020.C008

/-! The deferred roots of forest segment 20 are solved: 9 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S020
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S020.todo =
    ([0x495c30a220110500a80a0074aa374013c000fc8] ++
    (Fall.S020.C001.current ++
    ([0x495c30a220110500a80a0074aa374013e0007c8] ++
    ([0x495c30a220110500a80a0074aa374013a0017c8] ++
    (Fall.S020.C004.current ++
    ([0x495c30a320110500a80a0074aa374011e0007c8] ++
    (Fall.S020.C006.current ++
    ([0x495470a320110500a80a0074aa370111e0007c8] ++
    Fall.S020.C008.current)))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S020.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Heavy.R40960.done
    (app Fall.S020.C001.done
    (app Heavy.R40963.done
    (app Heavy.R40964.done
    (app Fall.S020.C004.done
    (app Heavy.R41008.done
    (app Fall.S020.C006.done
    (app Heavy.R41508.done
    Fall.S020.C008.done))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S020
