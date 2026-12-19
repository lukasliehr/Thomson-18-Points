import T18.DeleteJoin
import T18.DeleteSeg.S191
import T18.DeleteFall.S191.C000
import T18.DeleteHeavy.S191.R391820
import T18.DeleteFall.S191.C002
import T18.DeleteHeavy.S191.R391829
import T18.DeleteFall.S191.C004
import T18.DeleteHeavy.S191.R392960
import T18.DeleteFall.S191.C006

/-! The deferred roots of forest segment 191 are solved: 7 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S191
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S191.todo =
    (Fall.S191.C000.current ++
    ([0x615c10a021140420970295100ef5501a9000b28] ++
    (Fall.S191.C002.current ++
    ([0x6158302120140400970295100ef550155810b28] ++
    (Fall.S191.C004.current ++
    ([0x6158302328148500d7029514143540103805588] ++
    Fall.S191.C006.current)))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S191.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S191.C000.done
    (app Heavy.R391820.done
    (app Fall.S191.C002.done
    (app Heavy.R391829.done
    (app Fall.S191.C004.done
    (app Heavy.R392960.done
    Fall.S191.C006.done))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S191
