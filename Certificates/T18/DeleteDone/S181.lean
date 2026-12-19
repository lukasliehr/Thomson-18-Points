import T18.DeleteJoin
import T18.DeleteSeg.S181
import T18.DeleteFall.S181.C000
import T18.DeleteHeavy.S181.R370734
import T18.DeleteHeavy.S181.R370737
import T18.DeleteHeavy.S181.R370738
import T18.DeleteFall.S181.C004
import T18.DeleteHeavy.S181.R370890
import T18.DeleteFall.S181.C006
import T18.DeleteHeavy.S181.R370929
import T18.DeleteFall.S181.C008
import T18.DeleteHeavy.S181.R370932
import T18.DeleteFall.S181.C010
import T18.DeleteHeavy.S181.R370955
import T18.DeleteFall.S181.C012
import T18.DeleteHeavy.S181.R371348
import T18.DeleteFall.S181.C014
import T18.DeleteHeavy.S181.R371434
import T18.DeleteFall.S181.C016
import T18.DeleteHeavy.S181.R371461
import T18.DeleteFall.S181.C018
import T18.DeleteHeavy.S181.R371470
import T18.DeleteFall.S181.C020
import T18.DeleteHeavy.S181.R371518
import T18.DeleteFall.S181.C022
import T18.DeleteHeavy.S181.R372320
import T18.DeleteFall.S181.C024

/-! The deferred roots of forest segment 181 are solved: 25 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S181
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S181.todo =
    (Fall.S181.C000.current ++
    ([0x6998102128148400e01e9515542d40543005508] ++
    ([0x6998102128140400e01e9515542d4054a005708] ++
    ([0x6998102128140400e01e9515542d4054b005508] ++
    (Fall.S181.C004.current ++
    ([0x69dc10a028140400e01e9515540508195102b10] ++
    (Fall.S181.C006.current ++
    ([0x69dc10a028140400a01e9515540da000b802d18] ++
    (Fall.S181.C008.current ++
    ([0x69dc10a028140400e01e9515540da002b002518] ++
    (Fall.S181.C010.current ++
    ([0x69dc30a028140400a01e95155401e8130100b90] ++
    (Fall.S181.C012.current ++
    ([0x691c10a029140420e01e951d142c080a820ab10] ++
    (Fall.S181.C014.current ++
    ([0x695c10a029140420a01e951d540540181100b98] ++
    (Fall.S181.C016.current ++
    ([0x695c10a029140400a01e951d540548185100b90] ++
    (Fall.S181.C018.current ++
    ([0x695c10a028140400e01e951d540508195102b10] ++
    (Fall.S181.C020.current ++
    ([0x695c10a028140400e01e951d540da002b002518] ++
    (Fall.S181.C022.current ++
    ([0x491c10a029150420e01e950454370158100ab08] ++
    Fall.S181.C024.current)))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S181.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S181.C000.done
    (app Heavy.R370734.done
    (app Heavy.R370737.done
    (app Heavy.R370738.done
    (app Fall.S181.C004.done
    (app Heavy.R370890.done
    (app Fall.S181.C006.done
    (app Heavy.R370929.done
    (app Fall.S181.C008.done
    (app Heavy.R370932.done
    (app Fall.S181.C010.done
    (app Heavy.R370955.done
    (app Fall.S181.C012.done
    (app Heavy.R371348.done
    (app Fall.S181.C014.done
    (app Heavy.R371434.done
    (app Fall.S181.C016.done
    (app Heavy.R371461.done
    (app Fall.S181.C018.done
    (app Heavy.R371470.done
    (app Fall.S181.C020.done
    (app Heavy.R371518.done
    (app Fall.S181.C022.done
    (app Heavy.R372320.done
    Fall.S181.C024.done))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S181
