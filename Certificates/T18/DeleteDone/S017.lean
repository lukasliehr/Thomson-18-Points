import T18.DeleteJoin
import T18.DeleteSeg.S017
import T18.DeleteFall.S017.C000
import T18.DeleteHeavy.S017.R36343
import T18.DeleteHeavy.S017.R36348
import T18.DeleteFall.S017.C003
import T18.DeleteHeavy.S017.R36353
import T18.DeleteHeavy.S017.R36355
import T18.DeleteFall.S017.C006
import T18.DeleteHeavy.S017.R36418
import T18.DeleteFall.S017.C008
import T18.DeleteHeavy.S017.R36583
import T18.DeleteHeavy.S017.R36584
import T18.DeleteFall.S017.C011
import T18.DeleteHeavy.S017.R36630
import T18.DeleteFall.S017.C013
import T18.DeleteHeavy.S017.R36633
import T18.DeleteFall.S017.C015
import T18.DeleteHeavy.S017.R36694
import T18.DeleteFall.S017.C017

/-! The deferred roots of forest segment 17 are solved: 18 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S017
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S017.todo =
    (Fall.S017.C000.current ++
    ([0x6998102020108500ac0a4074aa15545aa055540] ++
    ([0x699c102020108500ac0a4074aa15545aa015540] ++
    (Fall.S017.C003.current ++
    ([0x699c10a020108500a80a0074aa15545aa0117c0] ++
    ([0x699c10a021108500a80a0074aa15545aa0107c0] ++
    (Fall.S017.C006.current ++
    ([0x699c10a021100520a80a0074aa15545a1402ac8] ++
    (Fall.S017.C008.current ++
    ([0x69dc30a021100500a80a0074aa155402ac12548] ++
    ([0x69dc30a020100500a80a0074aa155402ac13548] ++
    (Fall.S017.C011.current ++
    ([0x69dc30a020100500a80a0074aa155413c000fc8] ++
    (Fall.S017.C013.current ++
    ([0x69dc30a020100500a80a0074aa155413e0007c8] ++
    (Fall.S017.C015.current ++
    ([0x69dc30a120100500a80a0074aa155411e0007c8] ++
    Fall.S017.C017.current))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S017.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S017.C000.done
    (app Heavy.R36343.done
    (app Heavy.R36348.done
    (app Fall.S017.C003.done
    (app Heavy.R36353.done
    (app Heavy.R36355.done
    (app Fall.S017.C006.done
    (app Heavy.R36418.done
    (app Fall.S017.C008.done
    (app Heavy.R36583.done
    (app Heavy.R36584.done
    (app Fall.S017.C011.done
    (app Heavy.R36630.done
    (app Fall.S017.C013.done
    (app Heavy.R36633.done
    (app Fall.S017.C015.done
    (app Heavy.R36694.done
    Fall.S017.C017.done)))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S017
