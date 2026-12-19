import T18.DeleteJoin
import T18.DeleteSeg.S178
import T18.DeleteFall.S178.C000
import T18.DeleteHeavy.S178.R365111
import T18.DeleteFall.S178.C002
import T18.DeleteHeavy.S178.R365170
import T18.DeleteFall.S178.C004
import T18.DeleteHeavy.S178.R365243
import T18.DeleteHeavy.S178.R365247
import T18.DeleteFall.S178.C007
import T18.DeleteHeavy.S178.R365884
import T18.DeleteFall.S178.C009

/-! The deferred roots of forest segment 178 are solved: 10 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S178
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S178.todo =
    (Fall.S178.C000.current ++
    ([0x4990102128158420e01e85055436825a8055500] ++
    (Fall.S178.C002.current ++
    ([0x49d4302128150400e01e850554368214b005508] ++
    (Fall.S178.C004.current ++
    ([0x6990102128158420e01e85055432825a8055500] ++
    ([0x6994102128158420e01e85055432825a8015500] ++
    (Fall.S178.C007.current ++
    ([0x691c112128150400e01e850d542d40055014b08] ++
    Fall.S178.C009.current))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S178.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S178.C000.done
    (app Heavy.R365111.done
    (app Fall.S178.C002.done
    (app Heavy.R365170.done
    (app Fall.S178.C004.done
    (app Heavy.R365243.done
    (app Heavy.R365247.done
    (app Fall.S178.C007.done
    (app Heavy.R365884.done
    Fall.S178.C009.done)))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S178
