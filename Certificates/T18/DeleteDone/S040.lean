import T18.DeleteJoin
import T18.DeleteSeg.S040
import T18.DeleteFall.S040.C000
import T18.DeleteHeavy.S040.R82435
import T18.DeleteFall.S040.C002
import T18.DeleteHeavy.S040.R82464
import T18.DeleteFall.S040.C004
import T18.DeleteHeavy.S040.R82488
import T18.DeleteFall.S040.C006
import T18.DeleteHeavy.S040.R82508
import T18.DeleteFall.S040.C008
import T18.DeleteHeavy.S040.R82573
import T18.DeleteFall.S040.C010
import T18.DeleteHeavy.S040.R82576
import T18.DeleteFall.S040.C012

/-! The deferred roots of forest segment 40 are solved: 13 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S040
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S040.todo =
    (Fall.S040.C000.current ++
    ([0x5950512220100520a40a855415378055501aa80] ++
    (Fall.S040.C002.current ++
    ([0x5110512320108520a40a85541537804d401ad08] ++
    (Fall.S040.C004.current ++
    ([0x5150512221100520a40a85541537805d401aa80] ++
    (Fall.S040.C006.current ++
    ([0x5110512221108520a40a85541537804e8015e08] ++
    (Fall.S040.C008.current ++
    ([0x511451a221100520a40a855415378054284aa08] ++
    (Fall.S040.C010.current ++
    ([0x511451a221100520a40a85541537805c080aa88] ++
    Fall.S040.C012.current)))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S040.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S040.C000.done
    (app Heavy.R82435.done
    (app Fall.S040.C002.done
    (app Heavy.R82464.done
    (app Fall.S040.C004.done
    (app Heavy.R82488.done
    (app Fall.S040.C006.done
    (app Heavy.R82508.done
    (app Fall.S040.C008.done
    (app Heavy.R82573.done
    (app Fall.S040.C010.done
    (app Heavy.R82576.done
    Fall.S040.C012.done))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S040
