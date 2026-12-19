import T18.DeleteJoin
import T18.DeleteSeg.S069
import T18.DeleteFall.S069.C000
import T18.DeleteHeavy.S069.R142011
import T18.DeleteFall.S069.C002
import T18.DeleteHeavy.S069.R142060
import T18.DeleteFall.S069.C004
import T18.DeleteHeavy.S069.R142063
import T18.DeleteFall.S069.C006

/-! The deferred roots of forest segment 69 are solved: 7 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S069
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S069.todo =
    (Fall.S069.C000.current ++
    ([0x61d470a220140500a00d70141472a812a811588] ++
    (Fall.S069.C002.current ++
    ([0x61d470a220140500a00d70141472a813c000f88] ++
    (Fall.S069.C004.current ++
    ([0x61d470a220140500a00d70141472a813a801588] ++
    Fall.S069.C006.current)))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S069.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S069.C000.done
    (app Heavy.R142011.done
    (app Fall.S069.C002.done
    (app Heavy.R142060.done
    (app Fall.S069.C004.done
    (app Heavy.R142063.done
    Fall.S069.C006.done))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S069
