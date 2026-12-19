import T18.DeleteJoin
import T18.DeleteSeg.S070
import T18.DeleteFall.S070.C000
import T18.DeleteHeavy.S070.R144267
import T18.DeleteFall.S070.C002
import T18.DeleteHeavy.S070.R144289
import T18.DeleteFall.S070.C004
import T18.DeleteHeavy.S070.R144685
import T18.DeleteHeavy.S070.R144686
import T18.DeleteHeavy.S070.R144687
import T18.DeleteFall.S070.C008
import T18.DeleteHeavy.S070.R144771
import T18.DeleteFall.S070.C010
import T18.DeleteHeavy.S070.R144880
import T18.DeleteHeavy.S070.R144881
import T18.DeleteFall.S070.C013
import T18.DeleteHeavy.S070.R144884
import T18.DeleteFall.S070.C015
import T18.DeleteHeavy.S070.R145121
import T18.DeleteFall.S070.C017

/-! The deferred roots of forest segment 70 are solved: 18 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S070
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S070.todo =
    (Fall.S070.C000.current ++
    ([0x41d0702221140540a00d70141436a812f815440] ++
    (Fall.S070.C002.current ++
    ([0x41d470a220140540a00d70141436a813c000f88] ++
    (Fall.S070.C004.current ++
    ([0x415470a221140540a00d70141422a012f86a510] ++
    ([0x415470a221140540a00d70141426a012f82a510] ++
    ([0x415470a221140540a00d701414268012f82b510] ++
    (Fall.S070.C008.current ++
    ([0x415470a320140540a00d70141422a011f86a510] ++
    (Fall.S070.C010.current ++
    ([0x4150702320148540a40d70141422a0155c6a510] ++
    ([0x4150702320148540a40d70141426a0155c2a510] ++
    (Fall.S070.C013.current ++
    ([0x4150702320148540a40d7014142780155c23510] ++
    (Fall.S070.C015.current ++
    ([0x415430a221140540a00d701414278012f823d10] ++
    Fall.S070.C017.current))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S070.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S070.C000.done
    (app Heavy.R144267.done
    (app Fall.S070.C002.done
    (app Heavy.R144289.done
    (app Fall.S070.C004.done
    (app Heavy.R144685.done
    (app Heavy.R144686.done
    (app Heavy.R144687.done
    (app Fall.S070.C008.done
    (app Heavy.R144771.done
    (app Fall.S070.C010.done
    (app Heavy.R144880.done
    (app Heavy.R144881.done
    (app Fall.S070.C013.done
    (app Heavy.R144884.done
    (app Fall.S070.C015.done
    (app Heavy.R145121.done
    Fall.S070.C017.done)))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S070
