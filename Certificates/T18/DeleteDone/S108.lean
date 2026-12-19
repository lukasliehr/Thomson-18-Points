import T18.DeleteJoin
import T18.DeleteSeg.S108
import T18.DeleteFall.S108.C000
import T18.DeleteHeavy.S108.R221239
import T18.DeleteFall.S108.C002
import T18.DeleteHeavy.S108.R222599
import T18.DeleteFall.S108.C004
import T18.DeleteHeavy.S108.R222656
import T18.DeleteFall.S108.C006
import T18.DeleteHeavy.S108.R222668
import T18.DeleteFall.S108.C008
import T18.DeleteHeavy.S108.R222688
import T18.DeleteFall.S108.C010
import T18.DeleteHeavy.S108.R222704
import T18.DeleteFall.S108.C012

/-! The deferred roots of forest segment 108 are solved: 13 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S108
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S108.todo =
    (Fall.S108.C000.current ++
    ([0x69d4302120140400800eaa940732a914a805588] ++
    (Fall.S108.C002.current ++
    ([0x69d410a021100500800eaa9007f2a81ac000f88] ++
    (Fall.S108.C004.current ++
    ([0x69d430a021100500800eaa9007f2a812c000f88] ++
    (Fall.S108.C006.current ++
    ([0x69d430a020100500800eaa9007f2a813c000f88] ++
    (Fall.S108.C008.current ++
    ([0x69d4302020100500800eaa9007f2a817c000f88] ++
    (Fall.S108.C010.current ++
    ([0x69d4302120100500800eaa9007f2a800f815c08] ++
    Fall.S108.C012.current)))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S108.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S108.C000.done
    (app Heavy.R221239.done
    (app Fall.S108.C002.done
    (app Heavy.R222599.done
    (app Fall.S108.C004.done
    (app Heavy.R222656.done
    (app Fall.S108.C006.done
    (app Heavy.R222668.done
    (app Fall.S108.C008.done
    (app Heavy.R222688.done
    (app Fall.S108.C010.done
    (app Heavy.R222704.done
    Fall.S108.C012.done))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S108
