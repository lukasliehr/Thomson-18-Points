import T18.DeleteJoin
import T18.DeleteSeg.S077
import T18.DeleteFall.S077.C000
import T18.DeleteHeavy.S077.R157774
import T18.DeleteFall.S077.C002
import T18.DeleteHeavy.S077.R157892
import T18.DeleteFall.S077.C004
import T18.DeleteHeavy.S077.R157920
import T18.DeleteHeavy.S077.R157921
import T18.DeleteHeavy.S077.R157927
import T18.DeleteHeavy.S077.R157928
import T18.DeleteHeavy.S077.R157929
import T18.DeleteHeavy.S077.R157930
import T18.DeleteFall.S077.C011
import T18.DeleteHeavy.S077.R157936
import T18.DeleteHeavy.S077.R157937
import T18.DeleteFall.S077.C014
import T18.DeleteHeavy.S077.R157945
import T18.DeleteHeavy.S077.R157948
import T18.DeleteFall.S077.C017
import T18.DeleteHeavy.S077.R158396
import T18.DeleteFall.S077.C019
import T18.DeleteHeavy.S077.R158401
import T18.DeleteFall.S077.C021
import T18.DeleteHeavy.S077.R158421
import T18.DeleteHeavy.S077.R158422
import T18.DeleteFall.S077.C024
import T18.DeleteHeavy.S077.R158424
import T18.DeleteFall.S077.C026
import T18.DeleteHeavy.S077.R158597
import T18.DeleteFall.S077.C028
import T18.DeleteHeavy.S077.R159448
import T18.DeleteFall.S077.C030
import T18.DeleteHeavy.S077.R159559
import T18.DeleteFall.S077.C032
import T18.DeleteHeavy.S077.R159631
import T18.DeleteFall.S077.C034
import T18.DeleteHeavy.S077.R159665
import T18.DeleteFall.S077.C036
import T18.DeleteHeavy.S077.R159740
import T18.DeleteFall.S077.C038

/-! The deferred roots of forest segment 77 are solved: 39 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S077
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S077.todo =
    (Fall.S077.C000.current ++
    ([0x61dc30a020140540a00d70155412a813c000f88] ++
    (Fall.S077.C002.current ++
    ([0x61d410a021140540a00d70155432a81a5002b88] ++
    (Fall.S077.C004.current ++
    ([0x61d430a020140540a00d70155432a802f813408] ++
    ([0x61d4302020140540a00d70155432a802f817408] ++
    ([0x61d430a020140540a00d70155432a813c000f88] ++
    ([0x61d430a020140540a00d70155432a8138001f88] ++
    ([0x61d430a020140540a00d70155432a813e000788] ++
    ([0x61d430a020140540a00d70155432a813a001788] ++
    (Fall.S077.C011.current ++
    ([0x61d4302020140540a00d70155432a817a001788] ++
    ([0x61d4302020140540a00d70155432a8178001f88] ++
    (Fall.S077.C014.current ++
    ([0x61d4302120140540a00d70155432a815a001788] ++
    ([0x61d0302120148540a00d70155432a8142c05588] ++
    (Fall.S077.C017.current ++
    ([0x41d430a022140540a00d70155436a002b813508] ++
    (Fall.S077.C019.current ++
    ([0x41d0302022140560a00d70155436a012b815540] ++
    (Fall.S077.C021.current ++
    ([0x41d430a022140540a00d70155436a013d000b88] ++
    ([0x41d430a022140540a00d70155436a013c000f88] ++
    (Fall.S077.C024.current ++
    ([0x41d430a022140540a00d70155436a013a001788] ++
    (Fall.S077.C026.current ++
    ([0x41d431a022140540a00d701554368013c000f88] ++
    (Fall.S077.C028.current ++
    ([0x615430a020140500a00d701d5472a813c000f88] ++
    (Fall.S077.C030.current ++
    ([0x615c31a020140540a00d701d5410a813c000f88] ++
    (Fall.S077.C032.current ++
    ([0x615c10a021140540a00d701d5412a81ac000f88] ++
    (Fall.S077.C034.current ++
    ([0x615c30a020140540a00d701d5412a813c000f88] ++
    (Fall.S077.C036.current ++
    ([0x615c11a023140540a00d701d540d2002d100b88] ++
    Fall.S077.C038.current)))))))))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S077.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S077.C000.done
    (app Heavy.R157774.done
    (app Fall.S077.C002.done
    (app Heavy.R157892.done
    (app Fall.S077.C004.done
    (app Heavy.R157920.done
    (app Heavy.R157921.done
    (app Heavy.R157927.done
    (app Heavy.R157928.done
    (app Heavy.R157929.done
    (app Heavy.R157930.done
    (app Fall.S077.C011.done
    (app Heavy.R157936.done
    (app Heavy.R157937.done
    (app Fall.S077.C014.done
    (app Heavy.R157945.done
    (app Heavy.R157948.done
    (app Fall.S077.C017.done
    (app Heavy.R158396.done
    (app Fall.S077.C019.done
    (app Heavy.R158401.done
    (app Fall.S077.C021.done
    (app Heavy.R158421.done
    (app Heavy.R158422.done
    (app Fall.S077.C024.done
    (app Heavy.R158424.done
    (app Fall.S077.C026.done
    (app Heavy.R158597.done
    (app Fall.S077.C028.done
    (app Heavy.R159448.done
    (app Fall.S077.C030.done
    (app Heavy.R159559.done
    (app Fall.S077.C032.done
    (app Heavy.R159631.done
    (app Fall.S077.C034.done
    (app Heavy.R159665.done
    (app Fall.S077.C036.done
    (app Heavy.R159740.done
    Fall.S077.C038.done))))))))))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S077
