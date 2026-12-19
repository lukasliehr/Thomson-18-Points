import T18.DeleteJoin
import T18.DeleteSeg.S183
import T18.DeleteFall.S183.C000
import T18.DeleteHeavy.S183.R376109
import T18.DeleteFall.S183.C002
import T18.DeleteHeavy.S183.R376394
import T18.DeleteFall.S183.C004
import T18.DeleteHeavy.S183.R376482
import T18.DeleteFall.S183.C006
import T18.DeleteHeavy.S183.R376504
import T18.DeleteFall.S183.C008
import T18.DeleteHeavy.S183.R376534
import T18.DeleteHeavy.S183.R376542
import T18.DeleteFall.S183.C011

/-! The deferred roots of forest segment 183 are solved: 12 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S183
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S183.todo =
    (Fall.S183.C000.current ++
    ([0x69d4202028140400e01f95151401f817011a820] ++
    (Fall.S183.C002.current ++
    ([0x695410a028140400a01f951d540548195100b90] ++
    (Fall.S183.C004.current ++
    ([0x695430a028140400a01f951d0409e800b90aa20] ++
    (Fall.S183.C006.current ++
    ([0x6954302028140400a01f951d540bc000b801d18] ++
    (Fall.S183.C008.current ++
    ([0x695430a128140400a01f951d0408e800b90aa20] ++
    ([0x6954302128140400a01f951d040ae800b90aa20] ++
    Fall.S183.C011.current))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S183.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S183.C000.done
    (app Heavy.R376109.done
    (app Fall.S183.C002.done
    (app Heavy.R376394.done
    (app Fall.S183.C004.done
    (app Heavy.R376482.done
    (app Fall.S183.C006.done
    (app Heavy.R376504.done
    (app Fall.S183.C008.done
    (app Heavy.R376534.done
    (app Heavy.R376542.done
    Fall.S183.C011.done)))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S183
