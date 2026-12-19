import T18.DeleteJoin
import T18.DeleteSeg.S170
import T18.DeleteFall.S170.C000
import T18.DeleteHeavy.S170.R348369
import T18.DeleteFall.S170.C002
import T18.DeleteHeavy.S170.R349892
import T18.DeleteFall.S170.C004

/-! The deferred roots of forest segment 170 are solved: 5 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S170
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S170.todo =
    (Fall.S170.C000.current ++
    ([0x4150712128148420e01d70142851506f0015540] ++
    (Fall.S170.C002.current ++
    ([0x411c31a328150400e01d501428374011f05a040] ++
    Fall.S170.C004.current)))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S170.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S170.C000.done
    (app Heavy.R348369.done
    (app Fall.S170.C002.done
    (app Heavy.R349892.done
    Fall.S170.C004.done))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S170
