import T18.DeleteJoin
import T18.DeleteSeg.S015
import T18.DeleteFall.S015.C000
import T18.DeleteHeavy.S015.R32081
import T18.DeleteFall.S015.C002
import T18.DeleteHeavy.S015.R32165
import T18.DeleteFall.S015.C004
import T18.DeleteHeavy.S015.R32261
import T18.DeleteFall.S015.C006
import T18.DeleteHeavy.S015.R32291
import T18.DeleteFall.S015.C008
import T18.DeleteHeavy.S015.R32302
import T18.DeleteFall.S015.C010
import T18.DeleteHeavy.S015.R32308
import T18.DeleteFall.S015.C012
import T18.DeleteHeavy.S015.R32369
import T18.DeleteFall.S015.C014

/-! The deferred roots of forest segment 15 are solved: 15 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S015
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S015.todo =
    (Fall.S015.C000.current ++
    ([0x695c312020110500a80a40742a355012ac15540] ++
    (Fall.S015.C002.current ++
    ([0x695c312120110500a80a00742a355014ac05548] ++
    (Fall.S015.C004.current ++
    ([0x491c112020118500ac0a40742a37505aa015540] ++
    (Fall.S015.C006.current ++
    ([0x491c11a021110520a80a40742a37505a0402ac8] ++
    (Fall.S015.C008.current ++
    ([0x491c11a021110520a80a00742a37505a1402ac8] ++
    (Fall.S015.C010.current ++
    ([0x491c11a021110500a80a00742a375058540aac8] ++
    (Fall.S015.C012.current ++
    ([0x495c11a021110500a80a00742a37501a5402ac8] ++
    Fall.S015.C014.current)))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S015.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S015.C000.done
    (app Heavy.R32081.done
    (app Fall.S015.C002.done
    (app Heavy.R32165.done
    (app Fall.S015.C004.done
    (app Heavy.R32261.done
    (app Fall.S015.C006.done
    (app Heavy.R32291.done
    (app Fall.S015.C008.done
    (app Heavy.R32302.done
    (app Fall.S015.C010.done
    (app Heavy.R32308.done
    (app Fall.S015.C012.done
    (app Heavy.R32369.done
    Fall.S015.C014.done))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S015
