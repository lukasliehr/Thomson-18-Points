import T18.DeleteJoin
import T18.DeleteSeg.S018
import T18.DeleteFall.S018.C000
import T18.DeleteHeavy.S018.R37083
import T18.DeleteFall.S018.C002
import T18.DeleteHeavy.S018.R37086
import T18.DeleteFall.S018.C004
import T18.DeleteHeavy.S018.R37089
import T18.DeleteFall.S018.C006
import T18.DeleteHeavy.S018.R37212
import T18.DeleteFall.S018.C008
import T18.DeleteHeavy.S018.R37280
import T18.DeleteFall.S018.C010
import T18.DeleteHeavy.S018.R37297
import T18.DeleteFall.S018.C012

/-! The deferred roots of forest segment 18 are solved: 13 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S018
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S018.todo =
    (Fall.S018.C000.current ++
    ([0x695c10a021100500a80a0074aa35541a5402ac8] ++
    (Fall.S018.C002.current ++
    ([0x695c10a021100500a80a0074aa35541ad000bc8] ++
    (Fall.S018.C004.current ++
    ([0x695c10a021100500a80a0074aa35541ae0007c8] ++
    (Fall.S018.C006.current ++
    ([0x695c30a020100500a80a0074aa355413e0007c8] ++
    (Fall.S018.C008.current ++
    ([0x695c30a120100500a80a0074aa355411e0007c8] ++
    (Fall.S018.C010.current ++
    ([0x695c302120100500a80a0074aa355415e0007c8] ++
    Fall.S018.C012.current)))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S018.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S018.C000.done
    (app Heavy.R37083.done
    (app Fall.S018.C002.done
    (app Heavy.R37086.done
    (app Fall.S018.C004.done
    (app Heavy.R37089.done
    (app Fall.S018.C006.done
    (app Heavy.R37212.done
    (app Fall.S018.C008.done
    (app Heavy.R37280.done
    (app Fall.S018.C010.done
    (app Heavy.R37297.done
    Fall.S018.C012.done))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S018
