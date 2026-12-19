import T18.DeleteJoin
import T18.DeleteSeg.S000

/-! The deferred roots of forest segment 0 are solved: 0 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S000
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S000.todo =
    [] := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S000.todo :=
  (congrArg (Done Whole.census) residual).mpr
    none

#print axioms completed
end Thomson18.Deletion.Images.Final.S000
