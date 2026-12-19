import T18.DeleteJoin
import T18.DeleteSeg.S064
import T18.DeleteFall.S064.C000
import T18.DeleteHeavy.S064.R131135
import T18.DeleteFall.S064.C002
import T18.DeleteHeavy.S064.R131189
import T18.DeleteFall.S064.C004
import T18.DeleteHeavy.S064.R131268
import T18.DeleteFall.S064.C006

/-! The deferred roots of forest segment 64 are solved: 7 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S064
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S064.todo =
    (Fall.S064.C000.current ++
    ([0x695c11a023140540800600fd540d2000ac02d98] ++
    (Fall.S064.C002.current ++
    ([0x695c11a022140540800e00fd540da002c100f88] ++
    (Fall.S064.C004.current ++
    ([0x695c31a022140540800600fd5409e000ac00d98] ++
    Fall.S064.C006.current)))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S064.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S064.C000.done
    (app Heavy.R131135.done
    (app Fall.S064.C002.done
    (app Heavy.R131189.done
    (app Fall.S064.C004.done
    (app Heavy.R131268.done
    Fall.S064.C006.done))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S064
