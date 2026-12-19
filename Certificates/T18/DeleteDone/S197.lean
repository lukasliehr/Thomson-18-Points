import T18.DeleteJoin
import T18.DeleteSeg.S197
import T18.DeleteFall.S197.C000
import T18.DeleteHeavy.S197.R403837
import T18.DeleteFall.S197.C002
import T18.DeleteHeavy.S197.R403930
import T18.DeleteFall.S197.C004
import T18.DeleteHeavy.S197.R404240
import T18.DeleteFall.S197.C006

/-! The deferred roots of forest segment 197 are solved: 7 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S197
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S197.todo =
    (Fall.S197.C000.current ++
    ([0x4990102120108420e852aa900fb6845a8055500] ++
    (Fall.S197.C002.current ++
    ([0x4990112120108420e852aa900fb6805a8055500] ++
    (Fall.S197.C004.current ++
    ([0x49d430a028140500e852aa8da10158134100518] ++
    Fall.S197.C006.current)))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S197.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S197.C000.done
    (app Heavy.R403837.done
    (app Fall.S197.C002.done
    (app Heavy.R403930.done
    (app Fall.S197.C004.done
    (app Heavy.R404240.done
    Fall.S197.C006.done))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S197
