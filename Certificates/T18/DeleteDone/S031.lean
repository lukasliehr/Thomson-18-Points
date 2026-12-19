import T18.DeleteJoin
import T18.DeleteSeg.S031
import T18.DeleteFall.S031.C000
import T18.DeleteHeavy.S031.R63712
import T18.DeleteFall.S031.C002
import T18.DeleteHeavy.S031.R63723
import T18.DeleteFall.S031.C004
import T18.DeleteHeavy.S031.R63747
import T18.DeleteFall.S031.C006
import T18.DeleteHeavy.S031.R63750
import T18.DeleteFall.S031.C008
import T18.DeleteHeavy.S031.R63754
import T18.DeleteFall.S031.C010
import T18.DeleteHeavy.S031.R64282
import T18.DeleteFall.S031.C012
import T18.DeleteHeavy.S031.R64314
import T18.DeleteFall.S031.C014
import T18.DeleteHeavy.S031.R64674
import T18.DeleteHeavy.S031.R64675
import T18.DeleteFall.S031.C017
import T18.DeleteHeavy.S031.R64736
import T18.DeleteFall.S031.C019
import T18.DeleteHeavy.S031.R64790
import T18.DeleteFall.S031.C021
import T18.DeleteHeavy.S031.R65108
import T18.DeleteFall.S031.C023
import T18.DeleteHeavy.S031.R65197
import T18.DeleteFall.S031.C025
import T18.DeleteHeavy.S031.R65200
import T18.DeleteFall.S031.C027

/-! The deferred roots of forest segment 31 are solved: 28 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S031
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S031.todo =
    (Fall.S031.C000.current ++
    ([0x491410a220118540ac0a0069a82d50115c2ad20] ++
    (Fall.S031.C002.current ++
    ([0x491410a220118540a80a0069a82d50117c2ad20] ++
    (Fall.S031.C004.current ++
    ([0x491410a221118540a80a0069a82d50107c2ad20] ++
    (Fall.S031.C006.current ++
    ([0x491410a221118540a80a0069e02d50107c23d20] ++
    (Fall.S031.C008.current ++
    ([0x491410a221118540a80a0069d02d50107c25d20] ++
    (Fall.S031.C010.current ++
    ([0x495410a221110540a80a0069e00d7023d2007d0] ++
    (Fall.S031.C012.current ++
    ([0x495410a221110540a80a0069d00d7025d2007d0] ++
    (Fall.S031.C014.current ++
    ([0x495430a220110540a80a0069a809f02ad2007d0] ++
    ([0x495430a220110540a80a0069a809d02ad2017d0] ++
    (Fall.S031.C017.current ++
    ([0x495430a220110540a80a0069d009f025d2007d0] ++
    (Fall.S031.C019.current ++
    ([0x4954302220110540a80a0069a80bd02ad2017d0] ++
    (Fall.S031.C021.current ++
    ([0x4954302320110540a80a0069e00af023d2007d0] ++
    (Fall.S031.C023.current ++
    ([0x4954302320118540a80a0069a8003e15612ad20] ++
    (Fall.S031.C025.current ++
    ([0x4954302320118540a80a0069e0003e156123d20] ++
    Fall.S031.C027.current))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S031.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S031.C000.done
    (app Heavy.R63712.done
    (app Fall.S031.C002.done
    (app Heavy.R63723.done
    (app Fall.S031.C004.done
    (app Heavy.R63747.done
    (app Fall.S031.C006.done
    (app Heavy.R63750.done
    (app Fall.S031.C008.done
    (app Heavy.R63754.done
    (app Fall.S031.C010.done
    (app Heavy.R64282.done
    (app Fall.S031.C012.done
    (app Heavy.R64314.done
    (app Fall.S031.C014.done
    (app Heavy.R64674.done
    (app Heavy.R64675.done
    (app Fall.S031.C017.done
    (app Heavy.R64736.done
    (app Fall.S031.C019.done
    (app Heavy.R64790.done
    (app Fall.S031.C021.done
    (app Heavy.R65108.done
    (app Fall.S031.C023.done
    (app Heavy.R65197.done
    (app Fall.S031.C025.done
    (app Heavy.R65200.done
    Fall.S031.C027.done)))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S031
