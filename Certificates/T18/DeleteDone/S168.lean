import T18.DeleteJoin
import T18.DeleteSeg.S168
import T18.DeleteFall.S168.C000
import T18.DeleteHeavy.S168.R344076
import T18.DeleteFall.S168.C002
import T18.DeleteHeavy.S168.R344211
import T18.DeleteFall.S168.C004

/-! The deferred roots of forest segment 168 are solved: 5 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S168
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S168.todo =
    (Fall.S168.C000.current ++
    ([0x49d430a022100540aa0200eda8015a13510aac0] ++
    (Fall.S168.C002.current ++
    ([0x7190102121148520aaab8049e008e0455403830] ++
    Fall.S168.C004.current)))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S168.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S168.C000.done
    (app Heavy.R344076.done
    (app Fall.S168.C002.done
    (app Heavy.R344211.done
    Fall.S168.C004.done))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S168
