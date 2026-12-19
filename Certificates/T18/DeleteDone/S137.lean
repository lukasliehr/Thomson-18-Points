import T18.DeleteJoin
import T18.DeleteSeg.S137
import T18.DeleteFall.S137.C000
import T18.DeleteHeavy.S137.R281556
import T18.DeleteHeavy.S137.R281557
import T18.DeleteFall.S137.C003
import T18.DeleteHeavy.S137.R281560
import T18.DeleteFall.S137.C005
import T18.DeleteHeavy.S137.R281570
import T18.DeleteFall.S137.C007
import T18.DeleteHeavy.S137.R282041
import T18.DeleteFall.S137.C009
import T18.DeleteHeavy.S137.R282140
import T18.DeleteFall.S137.C011
import T18.DeleteHeavy.S137.R282165
import T18.DeleteFall.S137.C013
import T18.DeleteHeavy.S137.R282252
import T18.DeleteFall.S137.C015
import T18.DeleteHeavy.S137.R282289
import T18.DeleteFall.S137.C017
import T18.DeleteHeavy.S137.R282303
import T18.DeleteFall.S137.C019
import T18.DeleteHeavy.S137.R282367
import T18.DeleteFall.S137.C021
import T18.DeleteHeavy.S137.R282373
import T18.DeleteFall.S137.C023
import T18.DeleteHeavy.S137.R282375
import T18.DeleteHeavy.S137.R282376
import T18.DeleteFall.S137.C026
import T18.DeleteHeavy.S137.R282397
import T18.DeleteFall.S137.C028
import T18.DeleteHeavy.S137.R282403
import T18.DeleteFall.S137.C030
import T18.DeleteHeavy.S137.R282407
import T18.DeleteFall.S137.C032
import T18.DeleteHeavy.S137.R282433
import T18.DeleteFall.S137.C034

/-! The deferred roots of forest segment 137 are solved: 35 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S137
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S137.todo =
    (Fall.S137.C000.current ++
    ([0x495c11a022150540a00d2a8c848da002d100b88] ++
    ([0x495c11a022150540a00d2a8c848da002c100f88] ++
    (Fall.S137.C003.current ++
    ([0x495c11a022150540a00d2a8c848d8003c100f88] ++
    (Fall.S137.C005.current ++
    ([0x495c11a022150540a00d2a8c848dc000f801c18] ++
    (Fall.S137.C007.current ++
    ([0x4914112122150540a00d2a8ca4ad4015c000f88] ++
    (Fall.S137.C009.current ++
    ([0x491411a023150540a00d2a8ca4ac200a5102b88] ++
    (Fall.S137.C011.current ++
    ([0x4954112122150540a00d2a8ca48d4000f815c08] ++
    (Fall.S137.C013.current ++
    ([0x495411a023150540a00d028ca48d284a8402b90] ++
    (Fall.S137.C015.current ++
    ([0x495411a022150540a00d2a8ca48da002b802518] ++
    (Fall.S137.C017.current ++
    ([0x495411a022150540a00d2a8ca48dc000f801c18] ++
    (Fall.S137.C019.current ++
    ([0x495431a022150540a00d028ca489e04a8400f90] ++
    (Fall.S137.C021.current ++
    ([0x495431a022150540a00d2a8ca489e000b800d18] ++
    (Fall.S137.C023.current ++
    ([0x495431a022150540a00d2a8ca489e000f800c18] ++
    ([0x495431a022150540a00d2a8ca489c000f801c18] ++
    (Fall.S137.C026.current ++
    ([0x4954312022150540a00d2a8ca48b4005c100f88] ++
    (Fall.S137.C028.current ++
    ([0x4954312022150540a00d2a8ca48bc001d100b88] ++
    (Fall.S137.C030.current ++
    ([0x4954312022150540a00d2a8ca48be000d100b88] ++
    (Fall.S137.C032.current ++
    ([0x4954312122150540a00d2a8ca4807c01c115808] ++
    Fall.S137.C034.current)))))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S137.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S137.C000.done
    (app Heavy.R281556.done
    (app Heavy.R281557.done
    (app Fall.S137.C003.done
    (app Heavy.R281560.done
    (app Fall.S137.C005.done
    (app Heavy.R281570.done
    (app Fall.S137.C007.done
    (app Heavy.R282041.done
    (app Fall.S137.C009.done
    (app Heavy.R282140.done
    (app Fall.S137.C011.done
    (app Heavy.R282165.done
    (app Fall.S137.C013.done
    (app Heavy.R282252.done
    (app Fall.S137.C015.done
    (app Heavy.R282289.done
    (app Fall.S137.C017.done
    (app Heavy.R282303.done
    (app Fall.S137.C019.done
    (app Heavy.R282367.done
    (app Fall.S137.C021.done
    (app Heavy.R282373.done
    (app Fall.S137.C023.done
    (app Heavy.R282375.done
    (app Heavy.R282376.done
    (app Fall.S137.C026.done
    (app Heavy.R282397.done
    (app Fall.S137.C028.done
    (app Heavy.R282403.done
    (app Fall.S137.C030.done
    (app Heavy.R282407.done
    (app Fall.S137.C032.done
    (app Heavy.R282433.done
    Fall.S137.C034.done))))))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S137
