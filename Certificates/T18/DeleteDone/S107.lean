import T18.DeleteJoin
import T18.DeleteSeg.S107
import T18.DeleteFall.S107.C000
import T18.DeleteHeavy.S107.R221035
import T18.DeleteFall.S107.C002
import T18.DeleteHeavy.S107.R221126
import T18.DeleteFall.S107.C004
import T18.DeleteHeavy.S107.R221144
import T18.DeleteFall.S107.C006

/-! The deferred roots of forest segment 107 are solved: 7 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S107
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S107.todo =
    (Fall.S107.C000.current ++
    ([0x69d4302120140440800eaa940732a814a805588] ++
    (Fall.S107.C002.current ++
    ([0x69d4102020140400840eaa940732a91aa815580] ++
    (Fall.S107.C004.current ++
    ([0x69d410a021140400800eaa940732a91a5002b88] ++
    Fall.S107.C006.current)))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S107.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S107.C000.done
    (app Heavy.R221035.done
    (app Fall.S107.C002.done
    (app Heavy.R221126.done
    (app Fall.S107.C004.done
    (app Heavy.R221144.done
    Fall.S107.C006.done))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S107
