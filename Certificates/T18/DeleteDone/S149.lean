import T18.DeleteJoin
import T18.DeleteSeg.S149
import T18.DeleteFall.S149.C000
import T18.DeleteHeavy.S149.R305352
import T18.DeleteFall.S149.C002
import T18.DeleteHeavy.S149.R305393
import T18.DeleteHeavy.S149.R305399
import T18.DeleteHeavy.S149.R305401
import T18.DeleteFall.S149.C006
import T18.DeleteHeavy.S149.R305433
import T18.DeleteFall.S149.C008
import T18.DeleteHeavy.S149.R305553
import T18.DeleteFall.S149.C010
import T18.DeleteHeavy.S149.R305571
import T18.DeleteFall.S149.C012
import T18.DeleteHeavy.S149.R305587
import T18.DeleteFall.S149.C014

/-! The deferred roots of forest segment 149 are solved: 15 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S149
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S149.todo =
    (Fall.S149.C000.current ++
    ([0x495411a222150540a00d3802780d01278400fa0] ++
    (Fall.S149.C002.current ++
    ([0x495411a222150540a00d38037811c0070500fa0] ++
    ([0x495411a222150540a00d38037813c0060500fa0] ++
    ([0x495411a222150540a00d38036013c203c200f88] ++
    (Fall.S149.C006.current ++
    ([0x4954312222150540a00d3800780b81278400fa0] ++
    (Fall.S149.C008.current ++
    ([0x495410a222150540a00d3801780c8127c400fa0] ++
    (Fall.S149.C010.current ++
    ([0x495410a222150540a00d3c02780d0123c400fa0] ++
    (Fall.S149.C012.current ++
    ([0x495410a222150540a00d38037811e0070500fa0] ++
    Fall.S149.C014.current)))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S149.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S149.C000.done
    (app Heavy.R305352.done
    (app Fall.S149.C002.done
    (app Heavy.R305393.done
    (app Heavy.R305399.done
    (app Heavy.R305401.done
    (app Fall.S149.C006.done
    (app Heavy.R305433.done
    (app Fall.S149.C008.done
    (app Heavy.R305553.done
    (app Fall.S149.C010.done
    (app Heavy.R305571.done
    (app Fall.S149.C012.done
    (app Heavy.R305587.done
    Fall.S149.C014.done))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S149
