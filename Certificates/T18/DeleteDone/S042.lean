import T18.DeleteJoin
import T18.DeleteSeg.S042
import T18.DeleteFall.S042.C000
import T18.DeleteHeavy.S042.R86062
import T18.DeleteFall.S042.C002
import T18.DeleteHeavy.S042.R86066
import T18.DeleteFall.S042.C004
import T18.DeleteHeavy.S042.R86068
import T18.DeleteHeavy.S042.R86071
import T18.DeleteFall.S042.C007
import T18.DeleteHeavy.S042.R86102
import T18.DeleteHeavy.S042.R86103
import T18.DeleteFall.S042.C010
import T18.DeleteHeavy.S042.R86190
import T18.DeleteFall.S042.C012
import T18.DeleteHeavy.S042.R86195
import T18.DeleteHeavy.S042.R86196
import T18.DeleteFall.S042.C015
import T18.DeleteHeavy.S042.R86198
import T18.DeleteFall.S042.C017
import T18.DeleteHeavy.S042.R86208
import T18.DeleteFall.S042.C019
import T18.DeleteHeavy.S042.R86228
import T18.DeleteFall.S042.C021
import T18.DeleteHeavy.S042.R86264
import T18.DeleteFall.S042.C023
import T18.DeleteHeavy.S042.R86268
import T18.DeleteFall.S042.C025
import T18.DeleteHeavy.S042.R86288
import T18.DeleteFall.S042.C027
import T18.DeleteHeavy.S042.R86291
import T18.DeleteHeavy.S042.R86292
import T18.DeleteFall.S042.C030
import T18.DeleteHeavy.S042.R86325
import T18.DeleteFall.S042.C032
import T18.DeleteHeavy.S042.R86328
import T18.DeleteFall.S042.C034
import T18.DeleteHeavy.S042.R86794
import T18.DeleteFall.S042.C036

/-! The deferred roots of forest segment 42 are solved: 37 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S042
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S042.todo =
    (Fall.S042.C000.current ++
    ([0x5118512120108520a40a855455370045505a908] ++
    (Fall.S042.C002.current ++
    ([0x5918512020100520a40a855455370055505aa80] ++
    (Fall.S042.C004.current ++
    ([0x5958512020100520a40a855455370055501aa80] ++
    ([0x5118512120108520a40a85545537004d501a908] ++
    (Fall.S042.C007.current ++
    ([0x5118512021108520a40a855455370055604aa08] ++
    ([0x5118512021108520a40a85545537004f8011e08] ++
    (Fall.S042.C010.current ++
    ([0x5118112120108520a40a855455370145505a908] ++
    (Fall.S042.C012.current ++
    ([0x5918112020108520a40a855455370155505aa00] ++
    ([0x5918112020100520a40a855455370155505aa80] ++
    (Fall.S042.C015.current ++
    ([0x5958112020100520a40a855455370155501aa80] ++
    (Fall.S042.C017.current ++
    ([0x5158112020100520a40a85545537015d501aa80] ++
    (Fall.S042.C019.current ++
    ([0x5118112120108520a40a85545537014d401ad08] ++
    (Fall.S042.C021.current ++
    ([0x5118112021108520a40a85545537014d401ae08] ++
    (Fall.S042.C023.current ++
    ([0x5158112021100520a40a85545537015d401aa80] ++
    (Fall.S042.C025.current ++
    ([0x5118112021108520a40a855455370155604aa08] ++
    (Fall.S042.C027.current ++
    ([0x5118112021108520a40a85545537014f8011e08] ++
    ([0x5118112021108520a40a85545537014e8015e08] ++
    (Fall.S042.C030.current ++
    ([0x511c11a021100520a40a855455370154284aa08] ++
    (Fall.S042.C032.current ++
    ([0x511c11a021100520a40a85545537015c080aa88] ++
    (Fall.S042.C034.current ++
    ([0x79d8512020100500a40a8554556a081aa805510] ++
    Fall.S042.C036.current)))))))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S042.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S042.C000.done
    (app Heavy.R86062.done
    (app Fall.S042.C002.done
    (app Heavy.R86066.done
    (app Fall.S042.C004.done
    (app Heavy.R86068.done
    (app Heavy.R86071.done
    (app Fall.S042.C007.done
    (app Heavy.R86102.done
    (app Heavy.R86103.done
    (app Fall.S042.C010.done
    (app Heavy.R86190.done
    (app Fall.S042.C012.done
    (app Heavy.R86195.done
    (app Heavy.R86196.done
    (app Fall.S042.C015.done
    (app Heavy.R86198.done
    (app Fall.S042.C017.done
    (app Heavy.R86208.done
    (app Fall.S042.C019.done
    (app Heavy.R86228.done
    (app Fall.S042.C021.done
    (app Heavy.R86264.done
    (app Fall.S042.C023.done
    (app Heavy.R86268.done
    (app Fall.S042.C025.done
    (app Heavy.R86288.done
    (app Fall.S042.C027.done
    (app Heavy.R86291.done
    (app Heavy.R86292.done
    (app Fall.S042.C030.done
    (app Heavy.R86325.done
    (app Fall.S042.C032.done
    (app Heavy.R86328.done
    (app Fall.S042.C034.done
    (app Heavy.R86794.done
    Fall.S042.C036.done))))))))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S042
