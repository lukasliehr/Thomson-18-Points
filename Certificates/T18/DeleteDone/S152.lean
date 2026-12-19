import T18.DeleteJoin
import T18.DeleteSeg.S152
import T18.DeleteFall.S152.C000
import T18.DeleteHeavy.S152.R311388
import T18.DeleteHeavy.S152.R311389
import T18.DeleteFall.S152.C003
import T18.DeleteHeavy.S152.R311409
import T18.DeleteFall.S152.C005
import T18.DeleteHeavy.S152.R312058
import T18.DeleteFall.S152.C007
import T18.DeleteHeavy.S152.R312276
import T18.DeleteFall.S152.C009
import T18.DeleteHeavy.S152.R312284
import T18.DeleteFall.S152.C011
import T18.DeleteHeavy.S152.R312298
import T18.DeleteFall.S152.C013
import T18.DeleteHeavy.S152.R313008
import T18.DeleteFall.S152.C015
import T18.DeleteHeavy.S152.R313157
import T18.DeleteHeavy.S152.R313158
import T18.DeleteFall.S152.C018
import T18.DeleteHeavy.S152.R313179
import T18.DeleteHeavy.S152.R313180
import T18.DeleteFall.S152.C021
import T18.DeleteHeavy.S152.R313203
import T18.DeleteFall.S152.C023
import T18.DeleteHeavy.S152.R313214
import T18.DeleteFall.S152.C025
import T18.DeleteHeavy.S152.R313239
import T18.DeleteHeavy.S152.R313240
import T18.DeleteFall.S152.C028
import T18.DeleteHeavy.S152.R313255
import T18.DeleteFall.S152.C030
import T18.DeleteHeavy.S152.R313261
import T18.DeleteFall.S152.C032
import T18.DeleteHeavy.S152.R313269
import T18.DeleteHeavy.S152.R313270
import T18.DeleteFall.S152.C035

/-! The deferred roots of forest segment 152 are solved: 36 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S152
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S152.todo =
    (Fall.S152.C000.current ++
    ([0x495450a020100500a8aa00f54a0de04d4200f50] ++
    ([0x495450a020100500a8aa00f54a0dc04d4201f50] ++
    (Fall.S152.C003.current ++
    ([0x495450a020100500a8aa00fd420de0455200f50] ++
    (Fall.S152.C005.current ++
    ([0x4954702120100500a8aa00f54a007a15c14d420] ++
    (Fall.S152.C007.current ++
    ([0x4954702120100500a8aa00f54a0ad04d4201750] ++
    (Fall.S152.C009.current ++
    ([0x4954702120100500a8aa00f5420ad04d5201750] ++
    (Fall.S152.C011.current ++
    ([0x4954702120100500a8aa00fd420ad0455201750] ++
    (Fall.S152.C013.current ++
    ([0x69d450a020100540a8aa00e0aa32091bc000f48] ++
    (Fall.S152.C015.current ++
    ([0x499450a020108540a8aa00e0aa36095aa011740] ++
    ([0x499450a021100540a8aa00e0aa36095aa010748] ++
    (Fall.S152.C018.current ++
    ([0x499450a021100540a8aa00e0aa36095ac000f48] ++
    ([0x499450a021100540a8aa00e0aa36095a4002f48] ++
    (Fall.S152.C021.current ++
    ([0x49d450a021100540a8aa00e0aa36091ac000f48] ++
    (Fall.S152.C023.current ++
    ([0x49d450a020100540a8aa00e0aa36091bc000f48] ++
    (Fall.S152.C025.current ++
    ([0x49d470a020100540a8aa00e0aa360913e000748] ++
    ([0x49d470a020100540a8aa00e0aa360913a001748] ++
    (Fall.S152.C028.current ++
    ([0x49d4702120100540a8aa00e0aa360900f415c08] ++
    (Fall.S152.C030.current ++
    ([0x49d470a120100540a8aa00e0aa360911a001748] ++
    (Fall.S152.C032.current ++
    ([0x49d4702120100540a8aa00e0aa360915a001748] ++
    ([0x49d4702120100540a8aa00e0aa360915e000748] ++
    Fall.S152.C035.current))))))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S152.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S152.C000.done
    (app Heavy.R311388.done
    (app Heavy.R311389.done
    (app Fall.S152.C003.done
    (app Heavy.R311409.done
    (app Fall.S152.C005.done
    (app Heavy.R312058.done
    (app Fall.S152.C007.done
    (app Heavy.R312276.done
    (app Fall.S152.C009.done
    (app Heavy.R312284.done
    (app Fall.S152.C011.done
    (app Heavy.R312298.done
    (app Fall.S152.C013.done
    (app Heavy.R313008.done
    (app Fall.S152.C015.done
    (app Heavy.R313157.done
    (app Heavy.R313158.done
    (app Fall.S152.C018.done
    (app Heavy.R313179.done
    (app Heavy.R313180.done
    (app Fall.S152.C021.done
    (app Heavy.R313203.done
    (app Fall.S152.C023.done
    (app Heavy.R313214.done
    (app Fall.S152.C025.done
    (app Heavy.R313239.done
    (app Heavy.R313240.done
    (app Fall.S152.C028.done
    (app Heavy.R313255.done
    (app Fall.S152.C030.done
    (app Heavy.R313261.done
    (app Fall.S152.C032.done
    (app Heavy.R313269.done
    (app Heavy.R313270.done
    Fall.S152.C035.done)))))))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S152
