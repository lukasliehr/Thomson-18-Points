import T18.DeleteJoin
import T18.DeleteSeg.S132
import T18.DeleteFall.S132.C000
import T18.DeleteHeavy.S132.R271115
import T18.DeleteFall.S132.C002
import T18.DeleteHeavy.S132.R271588
import T18.DeleteFall.S132.C004
import T18.DeleteHeavy.S132.R271596
import T18.DeleteFall.S132.C006
import T18.DeleteHeavy.S132.R271623
import T18.DeleteHeavy.S132.R271624
import T18.DeleteFall.S132.C009
import T18.DeleteHeavy.S132.R271635
import T18.DeleteHeavy.S132.R271637
import T18.DeleteFall.S132.C012
import T18.DeleteHeavy.S132.R271640
import T18.DeleteFall.S132.C014
import T18.DeleteHeavy.S132.R271648
import T18.DeleteFall.S132.C016
import T18.DeleteHeavy.S132.R271659
import T18.DeleteFall.S132.C018
import T18.DeleteHeavy.S132.R272367
import T18.DeleteFall.S132.C020
import T18.DeleteHeavy.S132.R272369
import T18.DeleteFall.S132.C022

/-! The deferred roots of forest segment 132 are solved: 23 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S132
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S132.todo =
    (Fall.S132.C000.current ++
    ([0x4954302122150540a00c2a89a080fc158121660] ++
    (Fall.S132.C002.current ++
    ([0x495410a023150540a00caa8d00b2a11a5002b88] ++
    (Fall.S132.C004.current ++
    ([0x495410a022150540a00caa8d00b2a11b4002f88] ++
    (Fall.S132.C006.current ++
    ([0x495430a022150540a00caa8d00b2a113c000f88] ++
    ([0x495430a022150540a00caa8d00b2a1138001f88] ++
    (Fall.S132.C009.current ++
    ([0x4954302022150540a00caa8d00b2a1178001f88] ++
    ([0x4954302022150540a00caa8d00b2a117c000f88] ++
    (Fall.S132.C012.current ++
    ([0x4954302122150540a00caa8d00b2a100f815c08] ++
    (Fall.S132.C014.current ++
    ([0x4954302122150540a00caa8d00b2a101f815808] ++
    (Fall.S132.C016.current ++
    ([0x4954302122150540a00caa8d00b2a115a001788] ++
    (Fall.S132.C018.current ++
    ([0x4910102122158560a40caa89a090a35a8055500] ++
    (Fall.S132.C020.current ++
    ([0x491410a122150540a00caa89a090a35a8011f80] ++
    Fall.S132.C022.current)))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S132.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S132.C000.done
    (app Heavy.R271115.done
    (app Fall.S132.C002.done
    (app Heavy.R271588.done
    (app Fall.S132.C004.done
    (app Heavy.R271596.done
    (app Fall.S132.C006.done
    (app Heavy.R271623.done
    (app Heavy.R271624.done
    (app Fall.S132.C009.done
    (app Heavy.R271635.done
    (app Heavy.R271637.done
    (app Fall.S132.C012.done
    (app Heavy.R271640.done
    (app Fall.S132.C014.done
    (app Heavy.R271648.done
    (app Fall.S132.C016.done
    (app Heavy.R271659.done
    (app Fall.S132.C018.done
    (app Heavy.R272367.done
    (app Fall.S132.C020.done
    (app Heavy.R272369.done
    Fall.S132.C022.done))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S132
