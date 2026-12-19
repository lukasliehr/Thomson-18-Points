import T18.DeleteJoin
import T18.DeleteSeg.S109
import T18.DeleteFall.S109.C000
import T18.DeleteHeavy.S109.R223735
import T18.DeleteFall.S109.C002
import T18.DeleteHeavy.S109.R224454
import T18.DeleteFall.S109.C004
import T18.DeleteHeavy.S109.R224692
import T18.DeleteFall.S109.C006
import T18.DeleteHeavy.S109.R224696
import T18.DeleteHeavy.S109.R224698
import T18.DeleteFall.S109.C009

/-! The deferred roots of forest segment 109 are solved: 10 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S109
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S109.todo =
    (Fall.S109.C000.current ++
    ([0x69d430a020100540800eaa9007b2a813c000f88] ++
    (Fall.S109.C002.current ++
    ([0x69d430a022100540800eaa9007b2a013c000f88] ++
    (Fall.S109.C004.current ++
    ([0x49d4302022100540800eaa9007b6a016a805588] ++
    (Fall.S109.C006.current ++
    ([0x49d4302022100540800eaa9007b6a0178001f88] ++
    ([0x49d4302022100540800eaa9007b6a017c000f88] ++
    Fall.S109.C009.current))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S109.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S109.C000.done
    (app Heavy.R223735.done
    (app Fall.S109.C002.done
    (app Heavy.R224454.done
    (app Fall.S109.C004.done
    (app Heavy.R224692.done
    (app Fall.S109.C006.done
    (app Heavy.R224696.done
    (app Heavy.R224698.done
    Fall.S109.C009.done)))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S109
