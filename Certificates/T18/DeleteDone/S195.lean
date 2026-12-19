import T18.DeleteJoin
import T18.DeleteSeg.S195
import T18.DeleteFall.S195.C000
import T18.DeleteHeavy.S195.R399580
import T18.DeleteFall.S195.C002
import T18.DeleteHeavy.S195.R399602
import T18.DeleteFall.S195.C004
import T18.DeleteHeavy.S195.R399818
import T18.DeleteFall.S195.C006

/-! The deferred roots of forest segment 195 are solved: 7 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S195
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S195.todo =
    (Fall.S195.C000.current ++
    ([0x415410a228150500d7028702680d014f8402f20] ++
    (Fall.S195.C002.current ++
    ([0x415410a228150500d7028b02700d014f4401f20] ++
    (Fall.S195.C004.current ++
    ([0x415420a228150500d70287005e09a11a844d048] ++
    Fall.S195.C006.current)))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S195.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S195.C000.done
    (app Heavy.R399580.done
    (app Fall.S195.C002.done
    (app Heavy.R399602.done
    (app Fall.S195.C004.done
    (app Heavy.R399818.done
    Fall.S195.C006.done))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S195
