import T18.DeleteJoin
import T18.DeleteSeg.S034
import T18.DeleteFall.S034.C000
import T18.DeleteHeavy.S034.R69950
import T18.DeleteFall.S034.C002
import T18.DeleteHeavy.S034.R69985
import T18.DeleteFall.S034.C004
import T18.DeleteHeavy.S034.R69991
import T18.DeleteFall.S034.C006
import T18.DeleteHeavy.S034.R70077
import T18.DeleteFall.S034.C008
import T18.DeleteHeavy.S034.R70080
import T18.DeleteFall.S034.C010
import T18.DeleteHeavy.S034.R70112
import T18.DeleteFall.S034.C012
import T18.DeleteHeavy.S034.R70706
import T18.DeleteFall.S034.C014
import T18.DeleteHeavy.S034.R71475
import T18.DeleteFall.S034.C016
import T18.DeleteHeavy.S034.R71477
import T18.DeleteFall.S034.C018
import T18.DeleteHeavy.S034.R71548
import T18.DeleteHeavy.S034.R71552
import T18.DeleteFall.S034.C021
import T18.DeleteHeavy.S034.R71559
import T18.DeleteFall.S034.C023
import T18.DeleteHeavy.S034.R71565
import T18.DeleteFall.S034.C025
import T18.DeleteHeavy.S034.R71577
import T18.DeleteHeavy.S034.R71578
import T18.DeleteFall.S034.C028
import T18.DeleteHeavy.S034.R71676

/-! The deferred roots of forest segment 34 are solved: 30 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S034
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S034.todo =
    (Fall.S034.C000.current ++
    ([0x491410a222118540a80a0069a815615aa0117c0] ++
    (Fall.S034.C002.current ++
    ([0x495430a222110540a80a0069a8156113a0017c8] ++
    (Fall.S034.C004.current ++
    ([0x4954302222110540a80a0069a8156117a0017c8] ++
    (Fall.S034.C006.current ++
    ([0x495430a022110540a80a0069a8157113c000fc8] ++
    (Fall.S034.C008.current ++
    ([0x495430a022110540a80a0069a8157113a0017c8] ++
    (Fall.S034.C010.current ++
    ([0x4954302122110540a80a0069a8157115a0017c8] ++
    (Fall.S034.C012.current ++
    ([0x4954302122110540a80a0069e8117115a0017c8] ++
    (Fall.S034.C014.current ++
    ([0x495410a222110540a80a0069c00de027c200fd0] ++
    (Fall.S034.C016.current ++
    ([0x495410a222110540a80a0069c00df027c2007d0] ++
    (Fall.S034.C018.current ++
    ([0x495430a222110540a80a006cb809f04a82007d0] ++
    ([0x495430a222110540a80a0069a009f02bc2007d0] ++
    (Fall.S034.C021.current ++
    ([0x495430a222110540a80a0069e009f023c2007d0] ++
    (Fall.S034.C023.current ++
    ([0x495430a222110540a80a0069c009f027c2007d0] ++
    (Fall.S034.C025.current ++
    ([0x495430a222110540a80a0069d009f025c2007d0] ++
    ([0x495430a222110540a80a0069d009d025c2017d0] ++
    (Fall.S034.C028.current ++
    [0x495430a322110540a80a0069c008f027c2007d0]))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S034.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S034.C000.done
    (app Heavy.R69950.done
    (app Fall.S034.C002.done
    (app Heavy.R69985.done
    (app Fall.S034.C004.done
    (app Heavy.R69991.done
    (app Fall.S034.C006.done
    (app Heavy.R70077.done
    (app Fall.S034.C008.done
    (app Heavy.R70080.done
    (app Fall.S034.C010.done
    (app Heavy.R70112.done
    (app Fall.S034.C012.done
    (app Heavy.R70706.done
    (app Fall.S034.C014.done
    (app Heavy.R71475.done
    (app Fall.S034.C016.done
    (app Heavy.R71477.done
    (app Fall.S034.C018.done
    (app Heavy.R71548.done
    (app Heavy.R71552.done
    (app Fall.S034.C021.done
    (app Heavy.R71559.done
    (app Fall.S034.C023.done
    (app Heavy.R71565.done
    (app Fall.S034.C025.done
    (app Heavy.R71577.done
    (app Heavy.R71578.done
    (app Fall.S034.C028.done
    Heavy.R71676.done)))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S034
