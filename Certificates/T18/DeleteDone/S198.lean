import T18.DeleteJoin
import T18.DeleteSeg.S198
import T18.DeleteFall.S198.C000
import T18.DeleteHeavy.S198.R406631
import T18.DeleteFall.S198.C002
import T18.DeleteHeavy.S198.R406839
import T18.DeleteFall.S198.C004
import T18.DeleteHeavy.S198.R407178
import T18.DeleteHeavy.S198.R407220
import T18.DeleteFall.S198.C007

/-! The deferred roots of forest segment 198 are solved: 8 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S198
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S198.todo =
    (Fall.S198.C000.current ++
    ([0x4954312128150500e8502a8504b68101f015808] ++
    (Fall.S198.C002.current ++
    ([0x695c212028150500e850228d0481f817011a840] ++
    (Fall.S198.C004.current ++
    ([0x4954312128150500e850aa89a00a50290605710] ++
    ([0x4990102028158520e850aa89a014855aa055500] ++
    Fall.S198.C007.current))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S198.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S198.C000.done
    (app Heavy.R406631.done
    (app Fall.S198.C002.done
    (app Heavy.R406839.done
    (app Fall.S198.C004.done
    (app Heavy.R407178.done
    (app Heavy.R407220.done
    Fall.S198.C007.done)))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S198
