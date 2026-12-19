import T18.DeleteJoin
import T18.DeleteSeg.S058
import T18.DeleteFall.S058.C000
import T18.DeleteHeavy.S058.R119663
import T18.DeleteHeavy.S058.R119668
import T18.DeleteFall.S058.C003
import T18.DeleteHeavy.S058.R119674
import T18.DeleteFall.S058.C005
import T18.DeleteHeavy.S058.R119704
import T18.DeleteFall.S058.C007
import T18.DeleteHeavy.S058.R119733
import T18.DeleteFall.S058.C009
import T18.DeleteHeavy.S058.R119749
import T18.DeleteFall.S058.C011
import T18.DeleteHeavy.S058.R119753
import T18.DeleteFall.S058.C013
import T18.DeleteHeavy.S058.R119844
import T18.DeleteFall.S058.C015
import T18.DeleteHeavy.S058.R119852
import T18.DeleteFall.S058.C017
import T18.DeleteHeavy.S058.R120046
import T18.DeleteFall.S058.C019
import T18.DeleteHeavy.S058.R120050
import T18.DeleteFall.S058.C021
import T18.DeleteHeavy.S058.R120182
import T18.DeleteHeavy.S058.R120184
import T18.DeleteFall.S058.C024
import T18.DeleteHeavy.S058.R120483
import T18.DeleteFall.S058.C026

/-! The deferred roots of forest segment 58 are solved: 27 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S058
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S058.todo =
    (Fall.S058.C000.current ++
    ([0x6998502120148500840e00f45452a85a8055580] ++
    ([0x699c502120148500840e00f45452a85a8015580] ++
    (Fall.S058.C003.current ++
    ([0x699c50a120140500800e00f45452a85a8011f80] ++
    (Fall.S058.C005.current ++
    ([0x699c50a020140500840e00f45452a85aa811580] ++
    (Fall.S058.C007.current ++
    ([0x699c50a021140500800e00f45452a858580aa88] ++
    (Fall.S058.C009.current ++
    ([0x69dc50a021140500800e00f45452a80aa818588] ++
    (Fall.S058.C011.current ++
    ([0x69dc50a020140500840e00f45452a81aa811580] ++
    (Fall.S058.C013.current ++
    ([0x69dc70a120140500800e00f45452a811a801588] ++
    (Fall.S058.C015.current ++
    ([0x69dc702120140500800e00f45452a815a801588] ++
    (Fall.S058.C017.current ++
    ([0x69d450a021140500800e00f45472a80aa818588] ++
    (Fall.S058.C019.current ++
    ([0x69d4502020140500840e00f45472a81aa815580] ++
    (Fall.S058.C021.current ++
    ([0x69d4702120140500800e00f45472a814a805588] ++
    ([0x69d4702120140500800e00f45472a815a801588] ++
    (Fall.S058.C024.current ++
    ([0x49d470a120140500800e00f454742811f845410] ++
    Fall.S058.C026.current)))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S058.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S058.C000.done
    (app Heavy.R119663.done
    (app Heavy.R119668.done
    (app Fall.S058.C003.done
    (app Heavy.R119674.done
    (app Fall.S058.C005.done
    (app Heavy.R119704.done
    (app Fall.S058.C007.done
    (app Heavy.R119733.done
    (app Fall.S058.C009.done
    (app Heavy.R119749.done
    (app Fall.S058.C011.done
    (app Heavy.R119753.done
    (app Fall.S058.C013.done
    (app Heavy.R119844.done
    (app Fall.S058.C015.done
    (app Heavy.R119852.done
    (app Fall.S058.C017.done
    (app Heavy.R120046.done
    (app Fall.S058.C019.done
    (app Heavy.R120050.done
    (app Fall.S058.C021.done
    (app Heavy.R120182.done
    (app Heavy.R120184.done
    (app Fall.S058.C024.done
    (app Heavy.R120483.done
    Fall.S058.C026.done))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S058
