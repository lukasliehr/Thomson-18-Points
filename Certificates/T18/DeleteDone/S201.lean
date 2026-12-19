import T18.DeleteJoin
import T18.DeleteSeg.S201
import T18.DeleteFall.S201.C000
import T18.DeleteHeavy.S201.R412375
import T18.DeleteFall.S201.C002
import T18.DeleteHeavy.S201.R412407
import T18.DeleteFall.S201.C004
import T18.DeleteHeavy.S201.R412699
import T18.DeleteFall.S201.C006
import T18.DeleteHeavy.S201.R412742
import T18.DeleteHeavy.S201.R412744
import T18.DeleteHeavy.S201.R412745
import T18.DeleteHeavy.S201.R412746
import T18.DeleteFall.S201.C011
import T18.DeleteHeavy.S201.R412786
import T18.DeleteFall.S201.C013
import T18.DeleteHeavy.S201.R412815
import T18.DeleteFall.S201.C015
import T18.DeleteHeavy.S201.R412825
import T18.DeleteFall.S201.C017
import T18.DeleteHeavy.S201.R412827
import T18.DeleteFall.S201.C019
import T18.DeleteHeavy.S201.R412850
import T18.DeleteHeavy.S201.R412853
import T18.DeleteFall.S201.C022
import T18.DeleteHeavy.S201.R413444
import T18.DeleteFall.S201.C024
import T18.DeleteHeavy.S201.R413471

/-! The deferred roots of forest segment 201 are solved: 26 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S201
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S201.todo =
    (Fall.S201.C000.current ++
    ([0x69d4302128100400f15201dc01555201f015808] ++
    (Fall.S201.C002.current ++
    ([0x69d4302128100400f15281dc01155201f015808] ++
    (Fall.S201.C004.current ++
    ([0x49d4702320110400d15281dd01402701f015808] ++
    (Fall.S201.C006.current ++
    ([0x49d4302028100400f15281dd01155212a015708] ++
    ([0x49d430a028100400f15281dd01155213a001708] ++
    ([0x49d4302028100400f15281dd01155216a005708] ++
    ([0x49d4302028100400f15281dd01155217a001708] ++
    (Fall.S201.C011.current ++
    ([0x49d4302128110400f15281dd01155000f015c08] ++
    (Fall.S201.C013.current ++
    ([0x4990502328118400f15281dd012d40550011708] ++
    (Fall.S201.C015.current ++
    ([0x499450a228110400f15281dd012d4001f011818] ++
    (Fall.S201.C017.current ++
    ([0x499450a328110400f01281dd012d4011f045480] ++
    (Fall.S201.C019.current ++
    ([0x49d4702228110400f01281dd010bd0454801710] ++
    ([0x49d4702328110400f01281dd0100f8158145480] ++
    (Fall.S201.C022.current ++
    ([0x699410a028100400f95281c554ad4001f011818] ++
    (Fall.S201.C024.current ++
    [0x69d4302128100400f81281c55480f8158145480]))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S201.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S201.C000.done
    (app Heavy.R412375.done
    (app Fall.S201.C002.done
    (app Heavy.R412407.done
    (app Fall.S201.C004.done
    (app Heavy.R412699.done
    (app Fall.S201.C006.done
    (app Heavy.R412742.done
    (app Heavy.R412744.done
    (app Heavy.R412745.done
    (app Heavy.R412746.done
    (app Fall.S201.C011.done
    (app Heavy.R412786.done
    (app Fall.S201.C013.done
    (app Heavy.R412815.done
    (app Fall.S201.C015.done
    (app Heavy.R412825.done
    (app Fall.S201.C017.done
    (app Heavy.R412827.done
    (app Fall.S201.C019.done
    (app Heavy.R412850.done
    (app Heavy.R412853.done
    (app Fall.S201.C022.done
    (app Heavy.R413444.done
    (app Fall.S201.C024.done
    Heavy.R413471.done)))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S201
