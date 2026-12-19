import T18.DeleteJoin
import T18.DeleteSeg.S014
import T18.DeleteFall.S014.C000
import T18.DeleteHeavy.S014.R30248
import T18.DeleteFall.S014.C002
import T18.DeleteHeavy.S014.R30556
import T18.DeleteFall.S014.C004

/-! The deferred roots of forest segment 14 are solved: 5 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S014
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S014.todo =
    (Fall.S014.C000.current ++
    ([0x691c112020108500ac0a40742a35545aa015540] ++
    (Fall.S014.C002.current ++
    ([0x695c312120100500a80a00742a355415e0007c8] ++
    Fall.S014.C004.current)))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S014.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S014.C000.done
    (app Heavy.R30248.done
    (app Fall.S014.C002.done
    (app Heavy.R30556.done
    Fall.S014.C004.done))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S014
