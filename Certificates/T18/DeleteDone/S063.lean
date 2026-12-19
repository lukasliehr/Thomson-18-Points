import T18.DeleteJoin
import T18.DeleteSeg.S063
import T18.DeleteFall.S063.C000
import T18.DeleteHeavy.S063.R130821
import T18.DeleteFall.S063.C002
import T18.DeleteHeavy.S063.R130841
import T18.DeleteFall.S063.C004
import T18.DeleteHeavy.S063.R130858
import T18.DeleteFall.S063.C006

/-! The deferred roots of forest segment 63 are solved: 7 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S063
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S063.todo =
    (Fall.S063.C000.current ++
    ([0x695430a022140540800e00fd5432a013c000f88] ++
    (Fall.S063.C002.current ++
    ([0x6954302122140540800e00fd5432a000f815c08] ++
    (Fall.S063.C004.current ++
    ([0x6954302122140540800e00fd5432a015a001788] ++
    Fall.S063.C006.current)))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S063.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S063.C000.done
    (app Heavy.R130821.done
    (app Fall.S063.C002.done
    (app Heavy.R130841.done
    (app Fall.S063.C004.done
    (app Heavy.R130858.done
    Fall.S063.C006.done))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S063
