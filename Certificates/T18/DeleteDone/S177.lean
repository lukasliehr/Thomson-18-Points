import T18.DeleteJoin
import T18.DeleteSeg.S177
import T18.DeleteFall.S177.C000
import T18.DeleteHeavy.S177.R362532
import T18.DeleteFall.S177.C002
import T18.DeleteHeavy.S177.R362538
import T18.DeleteFall.S177.C004
import T18.DeleteHeavy.S177.R362548
import T18.DeleteFall.S177.C006
import T18.DeleteHeavy.S177.R362981
import T18.DeleteFall.S177.C008
import T18.DeleteHeavy.S177.R363069
import T18.DeleteFall.S177.C010
import T18.DeleteHeavy.S177.R363071
import T18.DeleteHeavy.S177.R363073
import T18.DeleteFall.S177.C013
import T18.DeleteHeavy.S177.R363179
import T18.DeleteFall.S177.C015
import T18.DeleteHeavy.S177.R363357
import T18.DeleteFall.S177.C017

/-! The deferred roots of forest segment 177 are solved: 18 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S177
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S177.todo =
    (Fall.S177.C000.current ++
    ([0x6998112128148420601e8515542d40551001588] ++
    (Fall.S177.C002.current ++
    ([0x6998112128148400e01e8515542d40543005508] ++
    (Fall.S177.C004.current ++
    ([0x699c112128140400e01e8515542d40055014b08] ++
    (Fall.S177.C006.current ++
    ([0x695410a029140420e01e851d5432820a8018b08] ++
    (Fall.S177.C008.current ++
    ([0x691c112128140400e01e851d542d40055014b08] ++
    (Fall.S177.C010.current ++
    ([0x691c112128148420e01e851c142d4015504a820] ++
    ([0x691c112128148420e01e851d042d4015500aa20] ++
    (Fall.S177.C013.current ++
    ([0x691c11a029140420e01e851d142c080a820ab10] ++
    (Fall.S177.C015.current ++
    ([0x695c312128140400e01e851c140a584a8205510] ++
    Fall.S177.C017.current))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S177.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S177.C000.done
    (app Heavy.R362532.done
    (app Fall.S177.C002.done
    (app Heavy.R362538.done
    (app Fall.S177.C004.done
    (app Heavy.R362548.done
    (app Fall.S177.C006.done
    (app Heavy.R362981.done
    (app Fall.S177.C008.done
    (app Heavy.R363069.done
    (app Fall.S177.C010.done
    (app Heavy.R363071.done
    (app Heavy.R363073.done
    (app Fall.S177.C013.done
    (app Heavy.R363179.done
    (app Fall.S177.C015.done
    (app Heavy.R363357.done
    Fall.S177.C017.done)))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S177
