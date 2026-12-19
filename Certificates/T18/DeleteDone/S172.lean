import T18.DeleteJoin
import T18.DeleteSeg.S172
import T18.DeleteFall.S172.C000
import T18.DeleteHeavy.S172.R352377
import T18.DeleteFall.S172.C002
import T18.DeleteHeavy.S172.R352905
import T18.DeleteFall.S172.C004
import T18.DeleteHeavy.S172.R352947
import T18.DeleteFall.S172.C006
import T18.DeleteHeavy.S172.R352951
import T18.DeleteFall.S172.C008
import T18.DeleteHeavy.S172.R352955
import T18.DeleteFall.S172.C010
import T18.DeleteHeavy.S172.R352967
import T18.DeleteHeavy.S172.R352968
import T18.DeleteFall.S172.C013
import T18.DeleteHeavy.S172.R353099
import T18.DeleteFall.S172.C015
import T18.DeleteHeavy.S172.R353108
import T18.DeleteFall.S172.C017
import T18.DeleteHeavy.S172.R353463
import T18.DeleteFall.S172.C019
import T18.DeleteHeavy.S172.R353477
import T18.DeleteHeavy.S172.R353479
import T18.DeleteFall.S172.C022
import T18.DeleteHeavy.S172.R353547
import T18.DeleteFall.S172.C024
import T18.DeleteHeavy.S172.R354011
import T18.DeleteFall.S172.C026

/-! The deferred roots of forest segment 172 are solved: 27 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S172
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S172.todo =
    (Fall.S172.C000.current ++
    ([0x4150502228150420e01d7014a837011ab015540] ++
    (Fall.S172.C002.current ++
    ([0x61d470a228140400e01d701ca8505002b013508] ++
    (Fall.S172.C004.current ++
    ([0x615410a029140420e01d701ca851506a011ab00] ++
    (Fall.S172.C006.current ++
    ([0x6154302128140400e01d701ca851506a0115f00] ++
    (Fall.S172.C008.current ++
    ([0x6150302128148420e01d701ca851506a0115540] ++
    (Fall.S172.C010.current ++
    ([0x61d0502029140420e01d701ca851501ab015440] ++
    ([0x61d0502028140420e01d701ca851501ab015540] ++
    (Fall.S172.C013.current ++
    ([0x61d030a028140400e01d701ca8555013f015040] ++
    (Fall.S172.C015.current ++
    ([0x61d0302128140400e01d701ca8555005f014848] ++
    (Fall.S172.C017.current ++
    ([0x615410a029150420a01d701ca835501a9000b88] ++
    (Fall.S172.C019.current ++
    ([0x6154302128150400a01d701ca8355015d000b88] ++
    ([0x6150302128150400e01d701ca8355010b405548] ++
    (Fall.S172.C022.current ++
    ([0x6150102229150420e01d701ca835401ab015440] ++
    (Fall.S172.C024.current ++
    ([0x41d470a228140400e01d701da8505002b013508] ++
    Fall.S172.C026.current)))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S172.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S172.C000.done
    (app Heavy.R352377.done
    (app Fall.S172.C002.done
    (app Heavy.R352905.done
    (app Fall.S172.C004.done
    (app Heavy.R352947.done
    (app Fall.S172.C006.done
    (app Heavy.R352951.done
    (app Fall.S172.C008.done
    (app Heavy.R352955.done
    (app Fall.S172.C010.done
    (app Heavy.R352967.done
    (app Heavy.R352968.done
    (app Fall.S172.C013.done
    (app Heavy.R353099.done
    (app Fall.S172.C015.done
    (app Heavy.R353108.done
    (app Fall.S172.C017.done
    (app Heavy.R353463.done
    (app Fall.S172.C019.done
    (app Heavy.R353477.done
    (app Heavy.R353479.done
    (app Fall.S172.C022.done
    (app Heavy.R353547.done
    (app Fall.S172.C024.done
    (app Heavy.R354011.done
    Fall.S172.C026.done))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S172
