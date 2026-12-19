import T18.DeleteJoin
import T18.DeleteSeg.S073
import T18.DeleteFall.S073.C000
import T18.DeleteHeavy.S073.R149757
import T18.DeleteFall.S073.C002
import T18.DeleteHeavy.S073.R149760
import T18.DeleteFall.S073.C004
import T18.DeleteHeavy.S073.R150138
import T18.DeleteFall.S073.C006
import T18.DeleteHeavy.S073.R150157
import T18.DeleteFall.S073.C008
import T18.DeleteHeavy.S073.R150163
import T18.DeleteFall.S073.C010
import T18.DeleteHeavy.S073.R150166
import T18.DeleteFall.S073.C012

/-! The deferred roots of forest segment 73 are solved: 13 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S073
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S073.todo =
    (Fall.S073.C000.current ++
    ([0x415c31a022140540a00d701414374113c000f88] ++
    (Fall.S073.C002.current ++
    ([0x415c31a022140540a00d701414374113a801588] ++
    (Fall.S073.C004.current ++
    ([0x615c31a022140540a00d701414354112a811588] ++
    (Fall.S073.C006.current ++
    ([0x6158312023140540a00d701414354112f815440] ++
    (Fall.S073.C008.current ++
    ([0x615c31a022140540a00d701414354113c000f88] ++
    (Fall.S073.C010.current ++
    ([0x615c31a022140540a00d701414354113a801588] ++
    Fall.S073.C012.current)))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S073.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S073.C000.done
    (app Heavy.R149757.done
    (app Fall.S073.C002.done
    (app Heavy.R149760.done
    (app Fall.S073.C004.done
    (app Heavy.R150138.done
    (app Fall.S073.C006.done
    (app Heavy.R150157.done
    (app Fall.S073.C008.done
    (app Heavy.R150163.done
    (app Fall.S073.C010.done
    (app Heavy.R150166.done
    Fall.S073.C012.done))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S073
