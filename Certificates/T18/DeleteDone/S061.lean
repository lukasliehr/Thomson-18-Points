import T18.DeleteJoin
import T18.DeleteSeg.S061
import T18.DeleteFall.S061.C000
import T18.DeleteHeavy.S061.R125467
import T18.DeleteHeavy.S061.R125472
import T18.DeleteFall.S061.C003
import T18.DeleteHeavy.S061.R125477
import T18.DeleteHeavy.S061.R125478
import T18.DeleteFall.S061.C006
import T18.DeleteHeavy.S061.R125556
import T18.DeleteFall.S061.C008
import T18.DeleteHeavy.S061.R125568
import T18.DeleteFall.S061.C010
import T18.DeleteHeavy.S061.R125593
import T18.DeleteFall.S061.C012
import T18.DeleteHeavy.S061.R125599
import T18.DeleteFall.S061.C014
import T18.DeleteHeavy.S061.R125819
import T18.DeleteFall.S061.C016
import T18.DeleteHeavy.S061.R125892
import T18.DeleteFall.S061.C018
import T18.DeleteHeavy.S061.R125912
import T18.DeleteFall.S061.C020
import T18.DeleteHeavy.S061.R125928
import T18.DeleteFall.S061.C022
import T18.DeleteHeavy.S061.R126934
import T18.DeleteFall.S061.C024

/-! The deferred roots of forest segment 61 are solved: 25 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S061
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S061.todo =
    (Fall.S061.C000.current ++
    ([0x6998102120148500840e00f55452a85a8055580] ++
    ([0x699c102120148500840e00f55452a85a8015580] ++
    (Fall.S061.C003.current ++
    ([0x699c10a120140500800e00f55452a85a8011f80] ++
    ([0x699c10a021140500800e00f55452a85a8010f88] ++
    (Fall.S061.C006.current ++
    ([0x69dc10a021140500800e00f55452a81ac000f88] ++
    (Fall.S061.C008.current ++
    ([0x69dc10a020140500800e00f55452a81bc000f88] ++
    (Fall.S061.C010.current ++
    ([0x69dc30a021140500800e00f55452a812c000f88] ++
    (Fall.S061.C012.current ++
    ([0x69dc30a020140500800e00f55452a813c000f88] ++
    (Fall.S061.C014.current ++
    ([0x69d410a021140500800e00f55472a81ac000f88] ++
    (Fall.S061.C016.current ++
    ([0x69d430a020140500800e00f55472a813c000f88] ++
    (Fall.S061.C018.current ++
    ([0x69d4302020140500800e00f55472a817c000f88] ++
    (Fall.S061.C020.current ++
    ([0x69d4302120140500800e00f55472a800f815c08] ++
    (Fall.S061.C022.current ++
    ([0x69d410a021140540800e00f55432a81ac000f88] ++
    Fall.S061.C024.current)))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S061.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S061.C000.done
    (app Heavy.R125467.done
    (app Heavy.R125472.done
    (app Fall.S061.C003.done
    (app Heavy.R125477.done
    (app Heavy.R125478.done
    (app Fall.S061.C006.done
    (app Heavy.R125556.done
    (app Fall.S061.C008.done
    (app Heavy.R125568.done
    (app Fall.S061.C010.done
    (app Heavy.R125593.done
    (app Fall.S061.C012.done
    (app Heavy.R125599.done
    (app Fall.S061.C014.done
    (app Heavy.R125819.done
    (app Fall.S061.C016.done
    (app Heavy.R125892.done
    (app Fall.S061.C018.done
    (app Heavy.R125912.done
    (app Fall.S061.C020.done
    (app Heavy.R125928.done
    (app Fall.S061.C022.done
    (app Heavy.R126934.done
    Fall.S061.C024.done))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S061
