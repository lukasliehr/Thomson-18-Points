import T18.DeleteJoin
import T18.DeleteSeg.S140
import T18.DeleteFall.S140.C000
import T18.DeleteHeavy.S140.R287619
import T18.DeleteFall.S140.C002
import T18.DeleteHeavy.S140.R287743
import T18.DeleteFall.S140.C004
import T18.DeleteHeavy.S140.R287756
import T18.DeleteFall.S140.C006
import T18.DeleteHeavy.S140.R287762
import T18.DeleteFall.S140.C008
import T18.DeleteHeavy.S140.R288104
import T18.DeleteFall.S140.C010
import T18.DeleteHeavy.S140.R288128
import T18.DeleteHeavy.S140.R288130
import T18.DeleteFall.S140.C013
import T18.DeleteHeavy.S140.R288254
import T18.DeleteFall.S140.C015
import T18.DeleteHeavy.S140.R288257
import T18.DeleteHeavy.S140.R288258
import T18.DeleteFall.S140.C018
import T18.DeleteHeavy.S140.R288272
import T18.DeleteFall.S140.C020
import T18.DeleteHeavy.S140.R288598
import T18.DeleteFall.S140.C022
import T18.DeleteHeavy.S140.R288608
import T18.DeleteFall.S140.C024
import T18.DeleteHeavy.S140.R288610
import T18.DeleteFall.S140.C026

/-! The deferred roots of forest segment 140 are solved: 27 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S140
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S140.todo =
    (Fall.S140.C000.current ++
    ([0x491411a023150540a00d3a04a42d2804a602b90] ++
    (Fall.S140.C002.current ++
    ([0x495411a023150540a00d3a04a08d2820a602b90] ++
    (Fall.S140.C004.current ++
    ([0x495411a023150540a00d1284a48d284a8402b90] ++
    (Fall.S140.C006.current ++
    ([0x495411a023150540a00d3a04a40d2804a602b90] ++
    (Fall.S140.C008.current ++
    ([0x4910302122150540a00d3a84acad00558001f88] ++
    (Fall.S140.C010.current ++
    ([0x4914302122150540a00d3a84acad00158001f88] ++
    ([0x4914302122150540a00d3a84acad0015c000f88] ++
    (Fall.S140.C013.current ++
    ([0x491410a122150540a00d3284acad4011f80a840] ++
    (Fall.S140.C015.current ++
    ([0x491410a122150540a00d1284acad4011f84a840] ++
    ([0x491410a122150540a00d3804ac2d4011f806a60] ++
    (Fall.S140.C018.current ++
    ([0x491410a123150540a00d3804ac2d4010f806a60] ++
    (Fall.S140.C020.current ++
    ([0x4954302022150540a00d3a84ac8bc001c100f88] ++
    (Fall.S140.C022.current ++
    ([0x495430a122150540a00d3804ac007c11c106a60] ++
    (Fall.S140.C024.current ++
    ([0x4954302122150540a00d1284ac807c15c14a840] ++
    Fall.S140.C026.current)))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S140.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S140.C000.done
    (app Heavy.R287619.done
    (app Fall.S140.C002.done
    (app Heavy.R287743.done
    (app Fall.S140.C004.done
    (app Heavy.R287756.done
    (app Fall.S140.C006.done
    (app Heavy.R287762.done
    (app Fall.S140.C008.done
    (app Heavy.R288104.done
    (app Fall.S140.C010.done
    (app Heavy.R288128.done
    (app Heavy.R288130.done
    (app Fall.S140.C013.done
    (app Heavy.R288254.done
    (app Fall.S140.C015.done
    (app Heavy.R288257.done
    (app Heavy.R288258.done
    (app Fall.S140.C018.done
    (app Heavy.R288272.done
    (app Fall.S140.C020.done
    (app Heavy.R288598.done
    (app Fall.S140.C022.done
    (app Heavy.R288608.done
    (app Fall.S140.C024.done
    (app Heavy.R288610.done
    Fall.S140.C026.done))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S140
