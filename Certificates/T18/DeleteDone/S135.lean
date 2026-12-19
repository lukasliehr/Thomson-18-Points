import T18.DeleteJoin
import T18.DeleteSeg.S135
import T18.DeleteFall.S135.C000
import T18.DeleteHeavy.S135.R276548
import T18.DeleteFall.S135.C002
import T18.DeleteHeavy.S135.R276911
import T18.DeleteFall.S135.C004
import T18.DeleteHeavy.S135.R276967
import T18.DeleteHeavy.S135.R276968
import T18.DeleteFall.S135.C007
import T18.DeleteHeavy.S135.R277187
import T18.DeleteFall.S135.C009
import T18.DeleteHeavy.S135.R277283
import T18.DeleteHeavy.S135.R277284
import T18.DeleteFall.S135.C012
import T18.DeleteHeavy.S135.R277289
import T18.DeleteFall.S135.C014
import T18.DeleteHeavy.S135.R277353
import T18.DeleteFall.S135.C016
import T18.DeleteHeavy.S135.R277357
import T18.DeleteHeavy.S135.R277358
import T18.DeleteFall.S135.C019
import T18.DeleteHeavy.S135.R277392
import T18.DeleteFall.S135.C021
import T18.DeleteHeavy.S135.R277411
import T18.DeleteHeavy.S135.R277412
import T18.DeleteFall.S135.C024

/-! The deferred roots of forest segment 135 are solved: 25 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S135
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S135.todo =
    (Fall.S135.C000.current ++
    ([0x69d4302020150540a00caa88a83029178001f88] ++
    (Fall.S135.C002.current ++
    ([0x69d4302022150540a00caa8ca801e0170100f90] ++
    (Fall.S135.C004.current ++
    ([0x69d4302022150540a00caa8ca80bc001c100f88] ++
    ([0x69d4302022150540a00caa8ca80bc001d100b88] ++
    (Fall.S135.C007.current ++
    ([0x699410a021150540a00caa8caa2d2002d100b88] ++
    (Fall.S135.C009.current ++
    ([0x69d410a020150540a00caa8caa0da002d100b88] ++
    ([0x69d410a020150540a00caa8caa0da002c100f88] ++
    (Fall.S135.C012.current ++
    ([0x69d410a020150540a00caa8caa0d8003c100f88] ++
    (Fall.S135.C014.current ++
    ([0x69d430a020150540a00caa8caa0160134100f90] ++
    (Fall.S135.C016.current ++
    ([0x69d4302020150540a00caa8caa0168174100b90] ++
    ([0x69d4302020150540a00caa8caa0160174100f90] ++
    (Fall.S135.C019.current ++
    ([0x69d4302020150540a00caa8caa01e0170100f90] ++
    (Fall.S135.C021.current ++
    ([0x69d430a020150540a00caa8caa09e000f800c18] ++
    ([0x69d430a020150540a00caa8caa09c000f801c18] ++
    Fall.S135.C024.current)))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S135.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S135.C000.done
    (app Heavy.R276548.done
    (app Fall.S135.C002.done
    (app Heavy.R276911.done
    (app Fall.S135.C004.done
    (app Heavy.R276967.done
    (app Heavy.R276968.done
    (app Fall.S135.C007.done
    (app Heavy.R277187.done
    (app Fall.S135.C009.done
    (app Heavy.R277283.done
    (app Heavy.R277284.done
    (app Fall.S135.C012.done
    (app Heavy.R277289.done
    (app Fall.S135.C014.done
    (app Heavy.R277353.done
    (app Fall.S135.C016.done
    (app Heavy.R277357.done
    (app Heavy.R277358.done
    (app Fall.S135.C019.done
    (app Heavy.R277392.done
    (app Fall.S135.C021.done
    (app Heavy.R277411.done
    (app Heavy.R277412.done
    Fall.S135.C024.done))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S135
