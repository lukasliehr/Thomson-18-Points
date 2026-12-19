import T18.DeleteJoin
import T18.DeleteSeg.S188
import T18.DeleteFall.S188.C000
import T18.DeleteHeavy.S188.R385056
import T18.DeleteHeavy.S188.R385057
import T18.DeleteFall.S188.C003
import T18.DeleteHeavy.S188.R385070
import T18.DeleteFall.S188.C005
import T18.DeleteHeavy.S188.R385139
import T18.DeleteFall.S188.C007
import T18.DeleteHeavy.S188.R385144
import T18.DeleteHeavy.S188.R385145
import T18.DeleteFall.S188.C010
import T18.DeleteHeavy.S188.R385154
import T18.DeleteFall.S188.C012
import T18.DeleteHeavy.S188.R385241
import T18.DeleteFall.S188.C014
import T18.DeleteHeavy.S188.R385247
import T18.DeleteHeavy.S188.R385250
import T18.DeleteFall.S188.C017
import T18.DeleteHeavy.S188.R385887
import T18.DeleteFall.S188.C019
import T18.DeleteHeavy.S188.R385903
import T18.DeleteFall.S188.C021
import T18.DeleteHeavy.S188.R386273
import T18.DeleteHeavy.S188.R386274
import T18.DeleteFall.S188.C024
import T18.DeleteHeavy.S188.R386283
import T18.DeleteFall.S188.C026
import T18.DeleteHeavy.S188.R386290
import T18.DeleteFall.S188.C028
import T18.DeleteHeavy.S188.R387068
import T18.DeleteFall.S188.C030
import T18.DeleteHeavy.S188.R387070

/-! The deferred roots of forest segment 188 are solved: 32 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S188
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S188.todo =
    (Fall.S188.C000.current ++
    ([0x4154312128150500d7028504542501650315f00] ++
    ([0x4150312128150500d7028504542501650315f80] ++
    (Fall.S188.C003.current ++
    ([0x6158312128150500d702850454350114b805508] ++
    (Fall.S188.C005.current ++
    ([0x4158312028150500d7028504543701178801f08] ++
    (Fall.S188.C007.current ++
    ([0x4158312128150500d702850454370101f015888] ++
    ([0x411c31a128150500d502850454370111f05a080] ++
    (Fall.S188.C010.current ++
    ([0x4158312128150500d702850454370115a801708] ++
    (Fall.S188.C012.current ++
    ([0x4154312028150500d7028504543781178001f08] ++
    (Fall.S188.C014.current ++
    ([0x415431a128150500d702850454270011f027030] ++
    ([0x4114312128150500d502850454378115f05a080] ++
    (Fall.S188.C017.current ++
    ([0x615c312028150500d7028501543411178001f08] ++
    (Fall.S188.C019.current ++
    ([0x6158312128150500d702850154341114b805508] ++
    (Fall.S188.C021.current ++
    ([0x4154312128150500d702850554368101f015808] ++
    ([0x4150312128150500d702850554368101f015888] ++
    (Fall.S188.C024.current ++
    ([0x4150312128150500d702850554368105f014888] ++
    (Fall.S188.C026.current ++
    ([0x4150312128150500d702850554368114a805708] ++
    (Fall.S188.C028.current ++
    ([0x4150312128150500d702850954329105f014888] ++
    (Fall.S188.C030.current ++
    [0x4114312128150500d502850954329115f05a080]))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S188.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S188.C000.done
    (app Heavy.R385056.done
    (app Heavy.R385057.done
    (app Fall.S188.C003.done
    (app Heavy.R385070.done
    (app Fall.S188.C005.done
    (app Heavy.R385139.done
    (app Fall.S188.C007.done
    (app Heavy.R385144.done
    (app Heavy.R385145.done
    (app Fall.S188.C010.done
    (app Heavy.R385154.done
    (app Fall.S188.C012.done
    (app Heavy.R385241.done
    (app Fall.S188.C014.done
    (app Heavy.R385247.done
    (app Heavy.R385250.done
    (app Fall.S188.C017.done
    (app Heavy.R385887.done
    (app Fall.S188.C019.done
    (app Heavy.R385903.done
    (app Fall.S188.C021.done
    (app Heavy.R386273.done
    (app Heavy.R386274.done
    (app Fall.S188.C024.done
    (app Heavy.R386283.done
    (app Fall.S188.C026.done
    (app Heavy.R386290.done
    (app Fall.S188.C028.done
    (app Heavy.R387068.done
    (app Fall.S188.C030.done
    Heavy.R387070.done)))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S188
