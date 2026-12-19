import T18.DeleteJoin
import T18.DeleteSeg.S023
import T18.DeleteFall.S023.C000
import T18.DeleteHeavy.S023.R47145
import T18.DeleteFall.S023.C002
import T18.DeleteHeavy.S023.R47183
import T18.DeleteFall.S023.C004
import T18.DeleteHeavy.S023.R47266
import T18.DeleteFall.S023.C006
import T18.DeleteHeavy.S023.R47308
import T18.DeleteFall.S023.C008
import T18.DeleteHeavy.S023.R47345
import T18.DeleteHeavy.S023.R47346
import T18.DeleteFall.S023.C011
import T18.DeleteHeavy.S023.R47348
import T18.DeleteFall.S023.C013

/-! The deferred roots of forest segment 23 are solved: 14 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S023
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S023.todo =
    (Fall.S023.C000.current ++
    ([0x695410a021110500a80a007caa35500aac18548] ++
    (Fall.S023.C002.current ++
    ([0x695410a021110500a80a007caa35501ac000fc8] ++
    (Fall.S023.C004.current ++
    ([0x695430a020110500a80a007caa355013c000fc8] ++
    (Fall.S023.C006.current ++
    ([0x6954302120110500a80a007caa355000fc15c08] ++
    (Fall.S023.C008.current ++
    ([0x6954302120110500a80a007caa355015a8015c8] ++
    ([0x6954302120110500a80a007caa355015a0017c8] ++
    (Fall.S023.C011.current ++
    ([0x6954302120110500a80a007caa355015e0007c8] ++
    Fall.S023.C013.current))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S023.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S023.C000.done
    (app Heavy.R47145.done
    (app Fall.S023.C002.done
    (app Heavy.R47183.done
    (app Fall.S023.C004.done
    (app Heavy.R47266.done
    (app Fall.S023.C006.done
    (app Heavy.R47308.done
    (app Fall.S023.C008.done
    (app Heavy.R47345.done
    (app Heavy.R47346.done
    (app Fall.S023.C011.done
    (app Heavy.R47348.done
    Fall.S023.C013.done)))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S023
