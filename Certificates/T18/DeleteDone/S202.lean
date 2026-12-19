import T18.DeleteJoin
import T18.DeleteSeg.S202
import T18.DeleteFall.S202.C000
import T18.DeleteHeavy.S202.R414848
import T18.DeleteHeavy.S202.R414856
import T18.DeleteFall.S202.C003
import T18.DeleteHeavy.S202.R414862
import T18.DeleteFall.S202.C005
import T18.DeleteHeavy.S202.R415127
import T18.DeleteHeavy.S202.R415128
import T18.DeleteHeavy.S202.R415130
import T18.DeleteFall.S202.C009
import T18.DeleteHeavy.S202.R415134
import T18.DeleteFall.S202.C011
import T18.DeleteHeavy.S202.R415138
import T18.DeleteFall.S202.C013
import T18.DeleteHeavy.S202.R415420
import T18.DeleteFall.S202.C015
import T18.DeleteHeavy.S202.R415669
import T18.DeleteFall.S202.C017

/-! The deferred roots of forest segment 202 are solved: 18 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S202
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S202.todo =
    (Fall.S202.C000.current ++
    ([0x61c430a028140500f81170355409d0054c01710] ++
    ([0x61c4302028140500f8117035540bd0054c01710] ++
    (Fall.S202.C003.current ++
    ([0x61c4302128140500f9517035540a50017105018] ++
    (Fall.S202.C005.current ++
    ([0x69d4302028140500f812aa80540b01454805730] ++
    ([0x69d4302028140500f812aa80540b81454801730] ++
    ([0x69d4302028140500f952aa80540b81017201038] ++
    (Fall.S202.C009.current ++
    ([0x69d4302028140500f952a0825400b915030aa40] ++
    (Fall.S202.C011.current ++
    ([0x69d4302028140500f812aa82740a81454801720] ++
    (Fall.S202.C013.current ++
    ([0x695430a028140500f953a08270055200f201428] ++
    (Fall.S202.C015.current ++
    ([0x695420a028150500f950228d04817813411a840] ++
    Fall.S202.C017.current))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S202.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S202.C000.done
    (app Heavy.R414848.done
    (app Heavy.R414856.done
    (app Fall.S202.C003.done
    (app Heavy.R414862.done
    (app Fall.S202.C005.done
    (app Heavy.R415127.done
    (app Heavy.R415128.done
    (app Heavy.R415130.done
    (app Fall.S202.C009.done
    (app Heavy.R415134.done
    (app Fall.S202.C011.done
    (app Heavy.R415138.done
    (app Fall.S202.C013.done
    (app Heavy.R415420.done
    (app Fall.S202.C015.done
    (app Heavy.R415669.done
    Fall.S202.C017.done)))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S202
