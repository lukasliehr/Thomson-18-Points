import T18.DeleteJoin
import T18.DeleteSeg.S194
import T18.DeleteFall.S194.C000
import T18.DeleteHeavy.S194.R398332
import T18.DeleteFall.S194.C002
import T18.DeleteHeavy.S194.R398468
import T18.DeleteFall.S194.C004
import T18.DeleteHeavy.S194.R398858
import T18.DeleteFall.S194.C006
import T18.DeleteHeavy.S194.R399298
import T18.DeleteFall.S194.C008

/-! The deferred roots of forest segment 194 are solved: 9 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S194
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S194.todo =
    (Fall.S194.C000.current ++
    ([0x415450a228110400d7028d140e0d5011714f040] ++
    (Fall.S194.C002.current ++
    ([0x415450a028140500d702a914540d5011714d440] ++
    (Fall.S194.C004.current ++
    ([0x4154702228150500d7028902700a814f4401f20] ++
    (Fall.S194.C006.current ++
    ([0x415410a229150500d70287035008794f0003848] ++
    Fall.S194.C008.current)))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S194.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S194.C000.done
    (app Heavy.R398332.done
    (app Fall.S194.C002.done
    (app Heavy.R398468.done
    (app Fall.S194.C004.done
    (app Heavy.R398858.done
    (app Fall.S194.C006.done
    (app Heavy.R399298.done
    Fall.S194.C008.done))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S194
