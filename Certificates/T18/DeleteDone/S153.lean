import T18.DeleteJoin
import T18.DeleteSeg.S153
import T18.DeleteFall.S153.C000
import T18.DeleteHeavy.S153.R313568
import T18.DeleteFall.S153.C002
import T18.DeleteHeavy.S153.R313591
import T18.DeleteFall.S153.C004
import T18.DeleteHeavy.S153.R313600
import T18.DeleteHeavy.S153.R313601
import T18.DeleteHeavy.S153.R313602
import T18.DeleteFall.S153.C008
import T18.DeleteHeavy.S153.R313621
import T18.DeleteFall.S153.C010
import T18.DeleteHeavy.S153.R313637
import T18.DeleteFall.S153.C012
import T18.DeleteHeavy.S153.R313655
import T18.DeleteFall.S153.C014
import T18.DeleteHeavy.S153.R313790
import T18.DeleteFall.S153.C016
import T18.DeleteHeavy.S153.R313800
import T18.DeleteFall.S153.C018
import T18.DeleteHeavy.S153.R313821
import T18.DeleteFall.S153.C020
import T18.DeleteHeavy.S153.R314284
import T18.DeleteFall.S153.C022
import T18.DeleteHeavy.S153.R315058
import T18.DeleteFall.S153.C024
import T18.DeleteHeavy.S153.R315188
import T18.DeleteFall.S153.C026
import T18.DeleteHeavy.S153.R315380
import T18.DeleteFall.S153.C028

/-! The deferred roots of forest segment 153 are solved: 29 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S153
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S153.todo =
    (Fall.S153.C000.current ++
    ([0x491450a021100540a8aa00e4aa37015ac000f48] ++
    (Fall.S153.C002.current ++
    ([0x495450a021100540a8aa00e4aa37011ac000f48] ++
    (Fall.S153.C004.current ++
    ([0x495450a020100540a8aa00e4aa37011bc000f48] ++
    ([0x495450a020100540a8aa00e4aa37011b8001f48] ++
    ([0x495450a020100540a8aa00e4aa37011ba001748] ++
    (Fall.S153.C008.current ++
    ([0x495470a020100540a8aa00e4aa370113c000f48] ++
    (Fall.S153.C010.current ++
    ([0x4954702120100540a8aa00e4aa370100f415c08] ++
    (Fall.S153.C012.current ++
    ([0x4954702120100540a8aa00e4aa370115a001748] ++
    (Fall.S153.C014.current ++
    ([0x491c10a120108540a8aa00e4aa37045a8011740] ++
    (Fall.S153.C016.current ++
    ([0x491c10a020108540a8aa00e4aa37045aa011740] ++
    (Fall.S153.C018.current ++
    ([0x495c30a020100540a8aa00e4aa370413c000f48] ++
    (Fall.S153.C020.current ++
    ([0x69dc50a020100540a8aa00e4aa0dc001e100748] ++
    (Fall.S153.C022.current ++
    ([0x49d4702120100540a8aa00e8aa340915a001748] ++
    (Fall.S153.C024.current ++
    ([0x4954702120100540a8aa00e8aa350915a001748] ++
    (Fall.S153.C026.current ++
    ([0x6994502120108540a8aa00ecaa2d40055414248] ++
    Fall.S153.C028.current)))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S153.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S153.C000.done
    (app Heavy.R313568.done
    (app Fall.S153.C002.done
    (app Heavy.R313591.done
    (app Fall.S153.C004.done
    (app Heavy.R313600.done
    (app Heavy.R313601.done
    (app Heavy.R313602.done
    (app Fall.S153.C008.done
    (app Heavy.R313621.done
    (app Fall.S153.C010.done
    (app Heavy.R313637.done
    (app Fall.S153.C012.done
    (app Heavy.R313655.done
    (app Fall.S153.C014.done
    (app Heavy.R313790.done
    (app Fall.S153.C016.done
    (app Heavy.R313800.done
    (app Fall.S153.C018.done
    (app Heavy.R313821.done
    (app Fall.S153.C020.done
    (app Heavy.R314284.done
    (app Fall.S153.C022.done
    (app Heavy.R315058.done
    (app Fall.S153.C024.done
    (app Heavy.R315188.done
    (app Fall.S153.C026.done
    (app Heavy.R315380.done
    Fall.S153.C028.done))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S153
