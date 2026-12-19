import T18.DeleteJoin
import T18.DeleteSeg.S006

/-! The deferred roots of forest segment 6 are solved: 0 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S006
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S006.todo =
    [] := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S006.todo :=
  (congrArg (Done Whole.census) residual).mpr
    none

#print axioms completed
end Thomson18.Deletion.Images.Final.S006
