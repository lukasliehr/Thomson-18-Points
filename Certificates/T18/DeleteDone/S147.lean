import T18.DeleteJoin
import T18.DeleteSeg.S147
import T18.DeleteFall.S147.C000
import T18.DeleteHeavy.S147.R301068
import T18.DeleteFall.S147.C002
import T18.DeleteHeavy.S147.R301123
import T18.DeleteFall.S147.C004
import T18.DeleteHeavy.S147.R301150
import T18.DeleteHeavy.S147.R301151
import T18.DeleteFall.S147.C007
import T18.DeleteHeavy.S147.R301158
import T18.DeleteFall.S147.C009
import T18.DeleteHeavy.S147.R301195
import T18.DeleteHeavy.S147.R301196
import T18.DeleteFall.S147.C012
import T18.DeleteHeavy.S147.R301205
import T18.DeleteFall.S147.C014
import T18.DeleteHeavy.S147.R301321
import T18.DeleteFall.S147.C016
import T18.DeleteHeavy.S147.R301642
import T18.DeleteFall.S147.C018
import T18.DeleteHeavy.S147.R302363
import T18.DeleteFall.S147.C020
import T18.DeleteHeavy.S147.R302403
import T18.DeleteFall.S147.C022
import T18.DeleteHeavy.S147.R302408
import T18.DeleteFall.S147.C024
import T18.DeleteHeavy.S147.R302775
import T18.DeleteHeavy.S147.R302785
import T18.DeleteFall.S147.C027
import T18.DeleteHeavy.S147.R302987
import T18.DeleteFall.S147.C029
import T18.DeleteHeavy.S147.R302996
import T18.DeleteFall.S147.C031
import T18.DeleteHeavy.S147.R303031
import T18.DeleteHeavy.S147.R303032
import T18.DeleteFall.S147.C034
import T18.DeleteHeavy.S147.R303036
import T18.DeleteHeavy.S147.R303037
import T18.DeleteFall.S147.C037

/-! The deferred roots of forest segment 147 are solved: 38 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S147
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S147.todo =
    (Fall.S147.C000.current ++
    ([0x4954302022150540a00d3502d01572058201f88] ++
    (Fall.S147.C002.current ++
    ([0x4954302022150540a00d3c02f011f201c200f88] ++
    (Fall.S147.C004.current ++
    ([0x4954302022150540a00d3802f0107001fa07c50] ++
    ([0x4954302022150540a00d3802f010f001fa07850] ++
    (Fall.S147.C007.current ++
    ([0x4954302022150540a00d3802f810f000fa07850] ++
    (Fall.S147.C009.current ++
    ([0x4954302022150540a00d3e02f010f201e200788] ++
    ([0x4954302022150540a00d3e02f010f201c200f88] ++
    (Fall.S147.C012.current ++
    ([0x4954302022150540a00d3a02f012f201c200f88] ++
    (Fall.S147.C014.current ++
    ([0x4954302122150540a00d34001f0ae121e00b848] ++
    (Fall.S147.C016.current ++
    ([0x495430a122150540a00d38023f10f0028505058] ++
    (Fall.S147.C018.current ++
    ([0x405431a222150540a00d2a0b80b2c202f813408] ++
    (Fall.S147.C020.current ++
    ([0x405410a222150540a00d2a0b80b2e21b4002f88] ++
    (Fall.S147.C022.current ++
    ([0x405430a222150540a00d2a0b80b2e202f813408] ++
    (Fall.S147.C024.current ++
    ([0x495430a222150540a00d2a0c10b2a102f813408] ++
    ([0x495430a222150540a00d2a0c10b2a113c000f88] ++
    (Fall.S147.C027.current ++
    ([0x495411a223150540a00d2a089092c11a4002f88] ++
    (Fall.S147.C029.current ++
    ([0x4954312222150540a00d2a089092c102f817408] ++
    (Fall.S147.C031.current ++
    ([0x495410a222150540a00d2a089092e11b4002f88] ++
    ([0x495410a222150540a00d2a089092e11b0003f88] ++
    (Fall.S147.C034.current ++
    ([0x495430a222150540a00d2a089092e102f813408] ++
    ([0x4954302222150540a00d2a089092e102f817408] ++
    Fall.S147.C037.current))))))))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S147.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S147.C000.done
    (app Heavy.R301068.done
    (app Fall.S147.C002.done
    (app Heavy.R301123.done
    (app Fall.S147.C004.done
    (app Heavy.R301150.done
    (app Heavy.R301151.done
    (app Fall.S147.C007.done
    (app Heavy.R301158.done
    (app Fall.S147.C009.done
    (app Heavy.R301195.done
    (app Heavy.R301196.done
    (app Fall.S147.C012.done
    (app Heavy.R301205.done
    (app Fall.S147.C014.done
    (app Heavy.R301321.done
    (app Fall.S147.C016.done
    (app Heavy.R301642.done
    (app Fall.S147.C018.done
    (app Heavy.R302363.done
    (app Fall.S147.C020.done
    (app Heavy.R302403.done
    (app Fall.S147.C022.done
    (app Heavy.R302408.done
    (app Fall.S147.C024.done
    (app Heavy.R302775.done
    (app Heavy.R302785.done
    (app Fall.S147.C027.done
    (app Heavy.R302987.done
    (app Fall.S147.C029.done
    (app Heavy.R302996.done
    (app Fall.S147.C031.done
    (app Heavy.R303031.done
    (app Heavy.R303032.done
    (app Fall.S147.C034.done
    (app Heavy.R303036.done
    (app Heavy.R303037.done
    Fall.S147.C037.done)))))))))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S147
