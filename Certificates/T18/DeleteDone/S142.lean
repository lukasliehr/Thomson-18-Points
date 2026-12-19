import T18.DeleteJoin
import T18.DeleteSeg.S142
import T18.DeleteFall.S142.C000
import T18.DeleteHeavy.S142.R291612
import T18.DeleteFall.S142.C002
import T18.DeleteHeavy.S142.R292150
import T18.DeleteFall.S142.C004
import T18.DeleteHeavy.S142.R292264
import T18.DeleteHeavy.S142.R292266
import T18.DeleteFall.S142.C007
import T18.DeleteHeavy.S142.R292714
import T18.DeleteFall.S142.C009
import T18.DeleteHeavy.S142.R292783
import T18.DeleteFall.S142.C011

/-! The deferred roots of forest segment 142 are solved: 12 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S142
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S142.todo =
    (Fall.S142.C000.current ++
    ([0x495411a023150540a00d3a04240d6005a600f90] ++
    (Fall.S142.C002.current ++
    ([0x491430a122150540a00d3a042c2d0011f805a60] ++
    (Fall.S142.C004.current ++
    ([0x491410a122150540a00d38042c2d4011f807a60] ++
    ([0x491410a122150540a00d3a042c2d4011f805a60] ++
    (Fall.S142.C007.current ++
    ([0x4954302022150540a00d3a042c0bc005a601f90] ++
    (Fall.S142.C009.current ++
    ([0x495430a122150540a00d38042c08fc068405a28] ++
    Fall.S142.C011.current))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S142.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S142.C000.done
    (app Heavy.R291612.done
    (app Fall.S142.C002.done
    (app Heavy.R292150.done
    (app Fall.S142.C004.done
    (app Heavy.R292264.done
    (app Heavy.R292266.done
    (app Fall.S142.C007.done
    (app Heavy.R292714.done
    (app Fall.S142.C009.done
    (app Heavy.R292783.done
    Fall.S142.C011.done)))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S142
