import T18.DeleteJoin
import T18.DeleteSeg.S022
import T18.DeleteFall.S022.C000
import T18.DeleteHeavy.S022.R45612
import T18.DeleteFall.S022.C002
import T18.DeleteHeavy.S022.R46793
import T18.DeleteHeavy.S022.R46796
import T18.DeleteFall.S022.C005
import T18.DeleteHeavy.S022.R46816
import T18.DeleteFall.S022.C007
import T18.DeleteHeavy.S022.R46836
import T18.DeleteFall.S022.C009
import T18.DeleteHeavy.S022.R46870
import T18.DeleteFall.S022.C011

/-! The deferred roots of forest segment 22 are solved: 12 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S022
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S022.todo =
    (Fall.S022.C000.current ++
    ([0x69d4302120108500a80a007caa1554007c15608] ++
    (Fall.S022.C002.current ++
    ([0x69d430a020110500a80a007caa155013c000fc8] ++
    ([0x69d430a020110500a80a007caa155013e0007c8] ++
    (Fall.S022.C005.current ++
    ([0x69d4302020110500a80a007caa155017c000fc8] ++
    (Fall.S022.C007.current ++
    ([0x69d4302120110500a80a007caa155000fc15c08] ++
    (Fall.S022.C009.current ++
    ([0x69d4302120110500a80a007caa155015a0017c8] ++
    Fall.S022.C011.current))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S022.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S022.C000.done
    (app Heavy.R45612.done
    (app Fall.S022.C002.done
    (app Heavy.R46793.done
    (app Heavy.R46796.done
    (app Fall.S022.C005.done
    (app Heavy.R46816.done
    (app Fall.S022.C007.done
    (app Heavy.R46836.done
    (app Fall.S022.C009.done
    (app Heavy.R46870.done
    Fall.S022.C011.done)))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S022
