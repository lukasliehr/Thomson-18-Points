import T18.DeleteJoin
import T18.DeleteSeg.S169
import T18.DeleteFall.S169.C000

/-! The deferred roots of forest segment 169 are solved: 1 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S169
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S169.todo =
    Fall.S169.C000.current := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S169.todo :=
  (congrArg (Done Whole.census) residual).mpr
    Fall.S169.C000.done

#print axioms completed
end Thomson18.Deletion.Images.Final.S169
