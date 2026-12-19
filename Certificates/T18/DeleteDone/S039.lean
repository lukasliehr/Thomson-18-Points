import T18.DeleteJoin
import T18.DeleteSeg.S039
import T18.DeleteFall.S039.C000
import T18.DeleteHeavy.S039.R81370
import T18.DeleteFall.S039.C002
import T18.DeleteHeavy.S039.R81374
import T18.DeleteHeavy.S039.R81375
import T18.DeleteFall.S039.C005
import T18.DeleteHeavy.S039.R81377
import T18.DeleteFall.S039.C007
import T18.DeleteHeavy.S039.R81397
import T18.DeleteFall.S039.C009
import T18.DeleteHeavy.S039.R81434
import T18.DeleteFall.S039.C011
import T18.DeleteHeavy.S039.R81452
import T18.DeleteHeavy.S039.R81454
import T18.DeleteFall.S039.C014
import T18.DeleteHeavy.S039.R81459
import T18.DeleteFall.S039.C016
import T18.DeleteHeavy.S039.R81523
import T18.DeleteFall.S039.C018
import T18.DeleteHeavy.S039.R81668
import T18.DeleteFall.S039.C020
import T18.DeleteHeavy.S039.R81680
import T18.DeleteFall.S039.C022
import T18.DeleteHeavy.S039.R81683
import T18.DeleteFall.S039.C024
import T18.DeleteHeavy.S039.R81694
import T18.DeleteFall.S039.C026
import T18.DeleteHeavy.S039.R81710
import T18.DeleteFall.S039.C028
import T18.DeleteHeavy.S039.R81733
import T18.DeleteFall.S039.C030
import T18.DeleteHeavy.S039.R81763
import T18.DeleteHeavy.S039.R81765
import T18.DeleteFall.S039.C033
import T18.DeleteHeavy.S039.R81843
import T18.DeleteFall.S039.C035
import T18.DeleteHeavy.S039.R81846
import T18.DeleteFall.S039.C037

/-! The deferred roots of forest segment 39 are solved: 38 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S039
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S039.todo =
    (Fall.S039.C000.current ++
    ([0x5190702320108520a40a855415368245505a108] ++
    (Fall.S039.C002.current ++
    ([0x5990502220108520a40a855415368255505aa00] ++
    ([0x5990502220100520a40a855415368255505aa80] ++
    (Fall.S039.C005.current ++
    ([0x59d0502220100520a40a855415368255501aa80] ++
    (Fall.S039.C007.current ++
    ([0x5190702320108520a40a855415368245405a508] ++
    (Fall.S039.C009.current ++
    ([0x5190502221108520a40a85541536824f4012e08] ++
    (Fall.S039.C011.current ++
    ([0x5190502221108520a40a855415368255604aa08] ++
    ([0x5190502221108520a40a85541536824f0013e08] ++
    (Fall.S039.C014.current ++
    ([0x5190502221108520a40a85541536824ea015608] ++
    (Fall.S039.C016.current ++
    ([0x519450a221100520a40a855415368254284aa08] ++
    (Fall.S039.C018.current ++
    ([0x5914502220100520a40a855415378215505aa80] ++
    (Fall.S039.C020.current ++
    ([0x5910502220108520a40a855415378255505aa00] ++
    (Fall.S039.C022.current ++
    ([0x5950502220100520a40a855415378255501aa80] ++
    (Fall.S039.C024.current ++
    ([0x5150502220100520a40a85541537825d501aa80] ++
    (Fall.S039.C026.current ++
    ([0x5110702320108520a40a85541537824d401a508] ++
    (Fall.S039.C028.current ++
    ([0x5150502221100520a40a85541537825d401aa80] ++
    (Fall.S039.C030.current ++
    ([0x5110502221108520a40a85541537824e8015e08] ++
    ([0x5110502221108520a40a85541537824ea015608] ++
    (Fall.S039.C033.current ++
    ([0x511450a221100520a40a855415378254284aa08] ++
    (Fall.S039.C035.current ++
    ([0x511450a221100520a40a85541537825c080aa88] ++
    Fall.S039.C037.current))))))))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S039.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S039.C000.done
    (app Heavy.R81370.done
    (app Fall.S039.C002.done
    (app Heavy.R81374.done
    (app Heavy.R81375.done
    (app Fall.S039.C005.done
    (app Heavy.R81377.done
    (app Fall.S039.C007.done
    (app Heavy.R81397.done
    (app Fall.S039.C009.done
    (app Heavy.R81434.done
    (app Fall.S039.C011.done
    (app Heavy.R81452.done
    (app Heavy.R81454.done
    (app Fall.S039.C014.done
    (app Heavy.R81459.done
    (app Fall.S039.C016.done
    (app Heavy.R81523.done
    (app Fall.S039.C018.done
    (app Heavy.R81668.done
    (app Fall.S039.C020.done
    (app Heavy.R81680.done
    (app Fall.S039.C022.done
    (app Heavy.R81683.done
    (app Fall.S039.C024.done
    (app Heavy.R81694.done
    (app Fall.S039.C026.done
    (app Heavy.R81710.done
    (app Fall.S039.C028.done
    (app Heavy.R81733.done
    (app Fall.S039.C030.done
    (app Heavy.R81763.done
    (app Heavy.R81765.done
    (app Fall.S039.C033.done
    (app Heavy.R81843.done
    (app Fall.S039.C035.done
    (app Heavy.R81846.done
    Fall.S039.C037.done)))))))))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S039
