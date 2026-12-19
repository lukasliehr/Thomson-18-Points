import T18.DeleteJoin
import T18.DeleteSeg.S097
import T18.DeleteFall.S097.C000
import T18.DeleteHeavy.S097.R198748
import T18.DeleteFall.S097.C002
import T18.DeleteHeavy.S097.R198755
import T18.DeleteFall.S097.C004
import T18.DeleteHeavy.S097.R198769
import T18.DeleteFall.S097.C006
import T18.DeleteHeavy.S097.R198816
import T18.DeleteFall.S097.C008
import T18.DeleteHeavy.S097.R198822
import T18.DeleteFall.S097.C010
import T18.DeleteHeavy.S097.R198854
import T18.DeleteFall.S097.C012
import T18.DeleteHeavy.S097.R198878
import T18.DeleteFall.S097.C014
import T18.DeleteHeavy.S097.R198889
import T18.DeleteFall.S097.C016
import T18.DeleteHeavy.S097.R198937
import T18.DeleteFall.S097.C018
import T18.DeleteHeavy.S097.R198966
import T18.DeleteFall.S097.C020
import T18.DeleteHeavy.S097.R198988
import T18.DeleteFall.S097.C022
import T18.DeleteHeavy.S097.R198990
import T18.DeleteHeavy.S097.R198991
import T18.DeleteFall.S097.C025

/-! The deferred roots of forest segment 97 are solved: 26 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S097
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S097.todo =
    (Fall.S097.C000.current ++
    ([0x6994502120108500840e8a9007f2a85a8015580] ++
    (Fall.S097.C002.current ++
    ([0x699450a121100500800e8a9007f2a85a8010f80] ++
    (Fall.S097.C004.current ++
    ([0x6994502020108500840e8a9007f2a85aa015580] ++
    (Fall.S097.C006.current ++
    ([0x699450a021100500800e8a9007f2a85ac000f88] ++
    (Fall.S097.C008.current ++
    ([0x699450a021100500800e8a9007f2a858580aa88] ++
    (Fall.S097.C010.current ++
    ([0x69d450a020100500800e8a9007f2a81aa811588] ++
    (Fall.S097.C012.current ++
    ([0x69d450a021100500800e8a9007f2a81ac000f88] ++
    (Fall.S097.C014.current ++
    ([0x69d450a020100500800e8a9007f2a81bc000f88] ++
    (Fall.S097.C016.current ++
    ([0x69d470a020100500800e8a9007f2a813c000f88] ++
    (Fall.S097.C018.current ++
    ([0x69d4702120100500800e8a9007f2a800f815c08] ++
    (Fall.S097.C020.current ++
    ([0x69d4702120100500800e8a9007f2a814a805588] ++
    (Fall.S097.C022.current ++
    ([0x69d4702120100500800e8a9007f2a815a801588] ++
    ([0x69d4702120100500800e8a9007f2a815a001788] ++
    Fall.S097.C025.current))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S097.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S097.C000.done
    (app Heavy.R198748.done
    (app Fall.S097.C002.done
    (app Heavy.R198755.done
    (app Fall.S097.C004.done
    (app Heavy.R198769.done
    (app Fall.S097.C006.done
    (app Heavy.R198816.done
    (app Fall.S097.C008.done
    (app Heavy.R198822.done
    (app Fall.S097.C010.done
    (app Heavy.R198854.done
    (app Fall.S097.C012.done
    (app Heavy.R198878.done
    (app Fall.S097.C014.done
    (app Heavy.R198889.done
    (app Fall.S097.C016.done
    (app Heavy.R198937.done
    (app Fall.S097.C018.done
    (app Heavy.R198966.done
    (app Fall.S097.C020.done
    (app Heavy.R198988.done
    (app Fall.S097.C022.done
    (app Heavy.R198990.done
    (app Heavy.R198991.done
    Fall.S097.C025.done)))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S097
