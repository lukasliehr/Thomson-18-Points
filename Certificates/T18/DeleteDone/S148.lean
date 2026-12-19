import T18.DeleteJoin
import T18.DeleteSeg.S148
import T18.DeleteFall.S148.C000
import T18.DeleteHeavy.S148.R303312
import T18.DeleteHeavy.S148.R303315
import T18.DeleteFall.S148.C003
import T18.DeleteHeavy.S148.R303331
import T18.DeleteFall.S148.C005
import T18.DeleteHeavy.S148.R303461
import T18.DeleteFall.S148.C007
import T18.DeleteHeavy.S148.R303471
import T18.DeleteFall.S148.C009
import T18.DeleteHeavy.S148.R303566
import T18.DeleteFall.S148.C011
import T18.DeleteHeavy.S148.R303576
import T18.DeleteFall.S148.C013
import T18.DeleteHeavy.S148.R304301
import T18.DeleteFall.S148.C015
import T18.DeleteHeavy.S148.R304314
import T18.DeleteHeavy.S148.R304315
import T18.DeleteFall.S148.C018
import T18.DeleteHeavy.S148.R304438
import T18.DeleteFall.S148.C020
import T18.DeleteHeavy.S148.R305045
import T18.DeleteFall.S148.C022
import T18.DeleteHeavy.S148.R305047
import T18.DeleteFall.S148.C024
import T18.DeleteHeavy.S148.R305108
import T18.DeleteHeavy.S148.R305109
import T18.DeleteFall.S148.C027

/-! The deferred roots of forest segment 148 are solved: 28 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S148
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S148.todo =
    (Fall.S148.C000.current ++
    ([0x495411a222150540a00d2a0cb08520194102f90] ++
    ([0x495411a222150540a00d2a0cb08d20114102f90] ++
    (Fall.S148.C003.current ++
    ([0x495411a222150540a00d2a0cb089a01a0102f90] ++
    (Fall.S148.C005.current ++
    ([0x495410a222150540a00d2a0cb889a01a0102f90] ++
    (Fall.S148.C007.current ++
    ([0x495410a222150540a00d2a0cb88d8003c100f88] ++
    (Fall.S148.C009.current ++
    ([0x495430a222150540a00daa0ca88160134100f90] ++
    (Fall.S148.C011.current ++
    ([0x495430a222150540a00daa0ca881e0130100f90] ++
    (Fall.S148.C013.current ++
    ([0x495411a222150540a00d3a04b08d20114102f90] ++
    (Fall.S148.C015.current ++
    ([0x495411a223150540a00d3804b08d60028600f90] ++
    ([0x495411a223150540a00d3804b00d60068600f90] ++
    (Fall.S148.C018.current ++
    ([0x495410a222150540a00d3a04b889a01a0102f90] ++
    (Fall.S148.C020.current ++
    ([0x495410a222150540a00d3804380da0078602f90] ++
    (Fall.S148.C022.current ++
    ([0x495410a222150540a00d3804380de0078600f90] ++
    (Fall.S148.C024.current ++
    ([0x4954302222150540a00d3804380bc0078601f90] ++
    ([0x4954302222150540a00d3804380be0078600f90] ++
    Fall.S148.C027.current))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S148.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S148.C000.done
    (app Heavy.R303312.done
    (app Heavy.R303315.done
    (app Fall.S148.C003.done
    (app Heavy.R303331.done
    (app Fall.S148.C005.done
    (app Heavy.R303461.done
    (app Fall.S148.C007.done
    (app Heavy.R303471.done
    (app Fall.S148.C009.done
    (app Heavy.R303566.done
    (app Fall.S148.C011.done
    (app Heavy.R303576.done
    (app Fall.S148.C013.done
    (app Heavy.R304301.done
    (app Fall.S148.C015.done
    (app Heavy.R304314.done
    (app Heavy.R304315.done
    (app Fall.S148.C018.done
    (app Heavy.R304438.done
    (app Fall.S148.C020.done
    (app Heavy.R305045.done
    (app Fall.S148.C022.done
    (app Heavy.R305047.done
    (app Fall.S148.C024.done
    (app Heavy.R305108.done
    (app Heavy.R305109.done
    Fall.S148.C027.done)))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S148
