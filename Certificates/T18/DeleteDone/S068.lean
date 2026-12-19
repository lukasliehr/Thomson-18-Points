import T18.DeleteJoin
import T18.DeleteSeg.S068
import T18.DeleteFall.S068.C000
import T18.DeleteHeavy.S068.R139300
import T18.DeleteFall.S068.C002
import T18.DeleteHeavy.S068.R139627
import T18.DeleteFall.S068.C004
import T18.DeleteHeavy.S068.R139631
import T18.DeleteFall.S068.C006
import T18.DeleteHeavy.S068.R140071
import T18.DeleteHeavy.S068.R140073
import T18.DeleteFall.S068.C009
import T18.DeleteHeavy.S068.R140105
import T18.DeleteFall.S068.C011
import T18.DeleteHeavy.S068.R140111
import T18.DeleteFall.S068.C013
import T18.DeleteHeavy.S068.R140126
import T18.DeleteHeavy.S068.R140127
import T18.DeleteFall.S068.C016
import T18.DeleteHeavy.S068.R140248
import T18.DeleteFall.S068.C018
import T18.DeleteHeavy.S068.R140250
import T18.DeleteFall.S068.C020
import T18.DeleteHeavy.S068.R140263
import T18.DeleteFall.S068.C022

/-! The deferred roots of forest segment 68 are solved: 23 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S068
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S068.todo =
    (Fall.S068.C000.current ++
    ([0x495430a222150540800e00ed5032a113c000f88] ++
    (Fall.S068.C002.current ++
    ([0x495410a222150540800e00e9d012e11b4002f88] ++
    (Fall.S068.C004.current ++
    ([0x495430a222150540800e00e9d012e102f813408] ++
    (Fall.S068.C006.current ++
    ([0x495411a222150540800e00e9c00da0278202f90] ++
    ([0x495411a222150540800e00e9c00de0278200f90] ++
    (Fall.S068.C009.current ++
    ([0x495431a222150540800a00edf009e0005c00e98] ++
    (Fall.S068.C011.current ++
    ([0x495431a222150540800e00e9c009e0278200f90] ++
    (Fall.S068.C013.current ++
    ([0x4954312222150540800a00edf00bc0005c01e98] ++
    ([0x4954312222150540800a00edf00be0005c00e98] ++
    (Fall.S068.C016.current ++
    ([0x495410a222150540800e00e9e00de023c200f90] ++
    (Fall.S068.C018.current ++
    ([0x495410a222150540800e00e9c00de027c200f90] ++
    (Fall.S068.C020.current ++
    ([0x495430a222150540800e00e9e009e023c200f90] ++
    Fall.S068.C022.current)))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S068.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S068.C000.done
    (app Heavy.R139300.done
    (app Fall.S068.C002.done
    (app Heavy.R139627.done
    (app Fall.S068.C004.done
    (app Heavy.R139631.done
    (app Fall.S068.C006.done
    (app Heavy.R140071.done
    (app Heavy.R140073.done
    (app Fall.S068.C009.done
    (app Heavy.R140105.done
    (app Fall.S068.C011.done
    (app Heavy.R140111.done
    (app Fall.S068.C013.done
    (app Heavy.R140126.done
    (app Heavy.R140127.done
    (app Fall.S068.C016.done
    (app Heavy.R140248.done
    (app Fall.S068.C018.done
    (app Heavy.R140250.done
    (app Fall.S068.C020.done
    (app Heavy.R140263.done
    Fall.S068.C022.done))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S068
