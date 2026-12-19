import T18.DeleteJoin
import T18.DeleteSeg.S072
import T18.DeleteFall.S072.C000
import T18.DeleteHeavy.S072.R147492
import T18.DeleteFall.S072.C002
import T18.DeleteHeavy.S072.R147539
import T18.DeleteFall.S072.C004
import T18.DeleteHeavy.S072.R147642
import T18.DeleteFall.S072.C006
import T18.DeleteHeavy.S072.R147672
import T18.DeleteFall.S072.C008
import T18.DeleteHeavy.S072.R147698
import T18.DeleteFall.S072.C010
import T18.DeleteHeavy.S072.R148106
import T18.DeleteFall.S072.C012
import T18.DeleteHeavy.S072.R148112
import T18.DeleteFall.S072.C014
import T18.DeleteHeavy.S072.R148122
import T18.DeleteFall.S072.C016
import T18.DeleteHeavy.S072.R148126
import T18.DeleteFall.S072.C018
import T18.DeleteHeavy.S072.R148273
import T18.DeleteFall.S072.C020
import T18.DeleteHeavy.S072.R148530
import T18.DeleteFall.S072.C022
import T18.DeleteHeavy.S072.R148588
import T18.DeleteFall.S072.C024
import T18.DeleteHeavy.S072.R148596
import T18.DeleteFall.S072.C026
import T18.DeleteHeavy.S072.R148856
import T18.DeleteFall.S072.C028
import T18.DeleteHeavy.S072.R148874
import T18.DeleteFall.S072.C030
import T18.DeleteHeavy.S072.R148954
import T18.DeleteFall.S072.C032
import T18.DeleteHeavy.S072.R149032
import T18.DeleteFall.S072.C034
import T18.DeleteHeavy.S072.R149034
import T18.DeleteFall.S072.C036
import T18.DeleteHeavy.S072.R149074
import T18.DeleteFall.S072.C038
import T18.DeleteHeavy.S072.R149112
import T18.DeleteFall.S072.C040
import T18.DeleteHeavy.S072.R149114
import T18.DeleteFall.S072.C042

/-! The deferred roots of forest segment 72 are solved: 43 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S072
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S072.todo =
    (Fall.S072.C000.current ++
    ([0x4154302322148540a00d7014142780157823c10] ++
    (Fall.S072.C002.current ++
    ([0x4150302322148540a40d7014142780155c23c10] ++
    (Fall.S072.C004.current ++
    ([0x415410a023140560a00d70141427801ab823c30] ++
    (Fall.S072.C006.current ++
    ([0x415430a023140540a00d701414278012f823c30] ++
    (Fall.S072.C008.current ++
    ([0x4150302122148540a40d7014142780155c23c30] ++
    (Fall.S072.C010.current ++
    ([0x415411a023140560a00d701414278023831ab80] ++
    (Fall.S072.C012.current ++
    ([0x415431a023140540a00d7014142780238312f80] ++
    (Fall.S072.C014.current ++
    ([0x4154312122148540a00d7014142780238315780] ++
    (Fall.S072.C016.current ++
    ([0x4150312122148540a40d70141427802383155c0] ++
    (Fall.S072.C018.current ++
    ([0x415471a222140540a00d701414378013c000f88] ++
    (Fall.S072.C020.current ++
    ([0x415411a223140540a00d70141437c01a5802a88] ++
    (Fall.S072.C022.current ++
    ([0x4150312223140560a00d70141437c012b815440] ++
    (Fall.S072.C024.current ++
    ([0x415431a222140540a00d70141437c002f813408] ++
    (Fall.S072.C026.current ++
    ([0x415411a023140560a00d70141432811ab84a830] ++
    (Fall.S072.C028.current ++
    ([0x415411a023140540a00d70141437c11a5802a88] ++
    (Fall.S072.C030.current ++
    ([0x415431a023140540a00d701414328112f84a830] ++
    (Fall.S072.C032.current ++
    ([0x415431a122140540a00d701414328111f84a830] ++
    (Fall.S072.C034.current ++
    ([0x415431a122140540a00d701414270011f827830] ++
    (Fall.S072.C036.current ++
    ([0x4154312122148540a00d701414328115784a830] ++
    (Fall.S072.C038.current ++
    ([0x4150312122148540a40d7014143281155c4a830] ++
    (Fall.S072.C040.current ++
    ([0x4150312122148540a40d7014142700155c27830] ++
    Fall.S072.C042.current)))))))))))))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S072.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S072.C000.done
    (app Heavy.R147492.done
    (app Fall.S072.C002.done
    (app Heavy.R147539.done
    (app Fall.S072.C004.done
    (app Heavy.R147642.done
    (app Fall.S072.C006.done
    (app Heavy.R147672.done
    (app Fall.S072.C008.done
    (app Heavy.R147698.done
    (app Fall.S072.C010.done
    (app Heavy.R148106.done
    (app Fall.S072.C012.done
    (app Heavy.R148112.done
    (app Fall.S072.C014.done
    (app Heavy.R148122.done
    (app Fall.S072.C016.done
    (app Heavy.R148126.done
    (app Fall.S072.C018.done
    (app Heavy.R148273.done
    (app Fall.S072.C020.done
    (app Heavy.R148530.done
    (app Fall.S072.C022.done
    (app Heavy.R148588.done
    (app Fall.S072.C024.done
    (app Heavy.R148596.done
    (app Fall.S072.C026.done
    (app Heavy.R148856.done
    (app Fall.S072.C028.done
    (app Heavy.R148874.done
    (app Fall.S072.C030.done
    (app Heavy.R148954.done
    (app Fall.S072.C032.done
    (app Heavy.R149032.done
    (app Fall.S072.C034.done
    (app Heavy.R149034.done
    (app Fall.S072.C036.done
    (app Heavy.R149074.done
    (app Fall.S072.C038.done
    (app Heavy.R149112.done
    (app Fall.S072.C040.done
    (app Heavy.R149114.done
    Fall.S072.C042.done))))))))))))))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S072
