import T18.DeleteJoin
import T18.DeleteSeg.S130
import T18.DeleteFall.S130.C000
import T18.DeleteHeavy.S130.R266620
import T18.DeleteHeavy.S130.R266622
import T18.DeleteFall.S130.C003
import T18.DeleteHeavy.S130.R266625
import T18.DeleteFall.S130.C005
import T18.DeleteHeavy.S130.R266632
import T18.DeleteFall.S130.C007
import T18.DeleteHeavy.S130.R267301
import T18.DeleteFall.S130.C009

/-! The deferred roots of forest segment 130 are solved: 10 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S130
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S130.todo =
    (Fall.S130.C000.current ++
    ([0x4954302022150540a00c2a8d04b2a1178001f88] ++
    ([0x4954302022150540a00c2a8d04b2a117c000f88] ++
    (Fall.S130.C003.current ++
    ([0x4954302122150540a00c2a8d04b2a100f815c08] ++
    (Fall.S130.C005.current ++
    ([0x4954302122150540a00c2a8d04b2a101f815808] ++
    (Fall.S130.C007.current ++
    ([0x695c30a020150540a00c2a8d0492a813c000f88] ++
    Fall.S130.C009.current))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S130.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S130.C000.done
    (app Heavy.R266620.done
    (app Heavy.R266622.done
    (app Fall.S130.C003.done
    (app Heavy.R266625.done
    (app Fall.S130.C005.done
    (app Heavy.R266632.done
    (app Fall.S130.C007.done
    (app Heavy.R267301.done
    Fall.S130.C009.done)))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S130
