import T18.DeleteJoin
import T18.DeleteSeg.S192
import T18.DeleteFall.S192.C000
import T18.DeleteHeavy.S192.R393318
import T18.DeleteFall.S192.C002
import T18.DeleteHeavy.S192.R393333
import T18.DeleteFall.S192.C004
import T18.DeleteHeavy.S192.R393389
import T18.DeleteFall.S192.C006
import T18.DeleteHeavy.S192.R393423
import T18.DeleteFall.S192.C008
import T18.DeleteHeavy.S192.R393635
import T18.DeleteFall.S192.C010
import T18.DeleteHeavy.S192.R393662
import T18.DeleteFall.S192.C012
import T18.DeleteHeavy.S192.R394209
import T18.DeleteFall.S192.C014
import T18.DeleteHeavy.S192.R394610
import T18.DeleteFall.S192.C016
import T18.DeleteHeavy.S192.R394639
import T18.DeleteFall.S192.C018
import T18.DeleteHeavy.S192.R394651
import T18.DeleteFall.S192.C020
import T18.DeleteHeavy.S192.R394985
import T18.DeleteFall.S192.C022

/-! The deferred roots of forest segment 192 are solved: 23 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S192
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S192.todo =
    (Fall.S192.C000.current ++
    ([0x4154702128140500d702951454370215a001708] ++
    (Fall.S192.C002.current ++
    ([0x4150702128148500d7029514543702143805508] ++
    (Fall.S192.C004.current ++
    ([0x415c30a028140500d702951454370113c000f08] ++
    (Fall.S192.C006.current ++
    ([0x61d8502028140520d7029514540d50155810310] ++
    (Fall.S192.C008.current ++
    ([0x615c10a029140500d702951d540d2802b002118] ++
    (Fall.S192.C010.current ++
    ([0x615c302128140500d702951c0400f815814aa20] ++
    (Fall.S192.C012.current ++
    ([0x6158302128150500d702950054351114b805508] ++
    (Fall.S192.C014.current ++
    ([0x615c30a028150500d7029509543011138001f08] ++
    (Fall.S192.C016.current ++
    ([0x6158102128158500d702950d540d40143805508] ++
    (Fall.S192.C018.current ++
    ([0x6118102028150520d702950d54095815581a090] ++
    (Fall.S192.C020.current ++
    ([0x4150302328158500d7029509d01243103805588] ++
    Fall.S192.C022.current)))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S192.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S192.C000.done
    (app Heavy.R393318.done
    (app Fall.S192.C002.done
    (app Heavy.R393333.done
    (app Fall.S192.C004.done
    (app Heavy.R393389.done
    (app Fall.S192.C006.done
    (app Heavy.R393423.done
    (app Fall.S192.C008.done
    (app Heavy.R393635.done
    (app Fall.S192.C010.done
    (app Heavy.R393662.done
    (app Fall.S192.C012.done
    (app Heavy.R394209.done
    (app Fall.S192.C014.done
    (app Heavy.R394610.done
    (app Fall.S192.C016.done
    (app Heavy.R394639.done
    (app Fall.S192.C018.done
    (app Heavy.R394651.done
    (app Fall.S192.C020.done
    (app Heavy.R394985.done
    Fall.S192.C022.done))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S192
