import T18.DeleteJoin
import T18.DeleteSeg.S182
import T18.DeleteFall.S182.C000
import T18.DeleteHeavy.S182.R373842
import T18.DeleteFall.S182.C002
import T18.DeleteHeavy.S182.R373844
import T18.DeleteFall.S182.C004
import T18.DeleteHeavy.S182.R373950
import T18.DeleteFall.S182.C006

/-! The deferred roots of forest segment 182 are solved: 7 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S182
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S182.todo =
    (Fall.S182.C000.current ++
    ([0x491c10a229150420e01e9509c02c1826820aa10] ++
    (Fall.S182.C002.current ++
    ([0x491c10a229150420e01e950dd02c0808310aa08] ++
    (Fall.S182.C004.current ++
    ([0x491450a229150420e01e9509c0130358100ab08] ++
    Fall.S182.C006.current)))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S182.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S182.C000.done
    (app Heavy.R373842.done
    (app Fall.S182.C002.done
    (app Heavy.R373844.done
    (app Fall.S182.C004.done
    (app Heavy.R373950.done
    Fall.S182.C006.done))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S182
