import T18.DeleteJoin
import T18.DeleteSeg.S131
import T18.DeleteFall.S131.C000
import T18.DeleteHeavy.S131.R268447
import T18.DeleteFall.S131.C002
import T18.DeleteHeavy.S131.R268763
import T18.DeleteHeavy.S131.R268764
import T18.DeleteFall.S131.C005
import T18.DeleteHeavy.S131.R268768
import T18.DeleteFall.S131.C007
import T18.DeleteHeavy.S131.R268835
import T18.DeleteHeavy.S131.R268836
import T18.DeleteFall.S131.C010
import T18.DeleteHeavy.S131.R268868
import T18.DeleteFall.S131.C012
import T18.DeleteHeavy.S131.R268879
import T18.DeleteFall.S131.C014
import T18.DeleteHeavy.S131.R268887
import T18.DeleteFall.S131.C016
import T18.DeleteHeavy.S131.R268891
import T18.DeleteFall.S131.C018
import T18.DeleteHeavy.S131.R268936
import T18.DeleteFall.S131.C020
import T18.DeleteHeavy.S131.R270114
import T18.DeleteFall.S131.C022

/-! The deferred roots of forest segment 131 are solved: 23 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S131
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S131.todo =
    (Fall.S131.C000.current ++
    ([0x495c30a020150540a00c2a8d8492a813c000f88] ++
    (Fall.S131.C002.current ++
    ([0x495c11a022150540a00c2a8d848da002d100b88] ++
    ([0x495c11a022150540a00c2a8d848da002c100f88] ++
    (Fall.S131.C005.current ++
    ([0x495c11a022150540a00c2a8d848d8003c100f88] ++
    (Fall.S131.C007.current ++
    ([0x495c31a022150540a00c2a8d848168134100b90] ++
    ([0x495c31a022150540a00c2a8d848160134100f90] ++
    (Fall.S131.C010.current ++
    ([0x495c312022150540a00c2a8d8481e0170100f90] ++
    (Fall.S131.C012.current ++
    ([0x491c21a022150540a00c2a8d8489e05a0400f90] ++
    (Fall.S131.C014.current ++
    ([0x495c31a022150540a00c2a8d8489e000b800d18] ++
    (Fall.S131.C016.current ++
    ([0x495c31a022150540a00c2a8d8489c000f801c18] ++
    (Fall.S131.C018.current ++
    ([0x495c312022150540a00c2a8d848bc001c100f88] ++
    (Fall.S131.C020.current ++
    ([0x491410a122150540a00c2a89a0ad4011f821660] ++
    Fall.S131.C022.current)))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S131.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S131.C000.done
    (app Heavy.R268447.done
    (app Fall.S131.C002.done
    (app Heavy.R268763.done
    (app Heavy.R268764.done
    (app Fall.S131.C005.done
    (app Heavy.R268768.done
    (app Fall.S131.C007.done
    (app Heavy.R268835.done
    (app Heavy.R268836.done
    (app Fall.S131.C010.done
    (app Heavy.R268868.done
    (app Fall.S131.C012.done
    (app Heavy.R268879.done
    (app Fall.S131.C014.done
    (app Heavy.R268887.done
    (app Fall.S131.C016.done
    (app Heavy.R268891.done
    (app Fall.S131.C018.done
    (app Heavy.R268936.done
    (app Fall.S131.C020.done
    (app Heavy.R270114.done
    Fall.S131.C022.done))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S131
