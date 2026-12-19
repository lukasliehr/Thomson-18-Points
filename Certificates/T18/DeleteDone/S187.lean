import T18.DeleteJoin
import T18.DeleteSeg.S187
import T18.DeleteFall.S187.C000
import T18.DeleteHeavy.S187.R383146
import T18.DeleteHeavy.S187.R383147
import T18.DeleteFall.S187.C003
import T18.DeleteHeavy.S187.R383151
import T18.DeleteHeavy.S187.R383152
import T18.DeleteHeavy.S187.R383154
import T18.DeleteFall.S187.C007
import T18.DeleteHeavy.S187.R383160
import T18.DeleteFall.S187.C009
import T18.DeleteHeavy.S187.R383163
import T18.DeleteHeavy.S187.R383164
import T18.DeleteFall.S187.C012
import T18.DeleteHeavy.S187.R383188
import T18.DeleteFall.S187.C014
import T18.DeleteHeavy.S187.R383221
import T18.DeleteFall.S187.C016
import T18.DeleteHeavy.S187.R383246
import T18.DeleteFall.S187.C018
import T18.DeleteHeavy.S187.R383250
import T18.DeleteFall.S187.C020
import T18.DeleteHeavy.S187.R383993
import T18.DeleteFall.S187.C022
import T18.DeleteHeavy.S187.R384287
import T18.DeleteFall.S187.C024
import T18.DeleteHeavy.S187.R384289
import T18.DeleteFall.S187.C026
import T18.DeleteHeavy.S187.R384306
import T18.DeleteFall.S187.C028
import T18.DeleteHeavy.S187.R384661
import T18.DeleteFall.S187.C030
import T18.DeleteHeavy.S187.R384932
import T18.DeleteFall.S187.C032

/-! The deferred roots of forest segment 187 are solved: 33 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S187
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S187.todo =
    (Fall.S187.C000.current ++
    ([0x41d050a029140520d70285145436821ab015080] ++
    ([0x41d050a029140520d60285145436821ab055080] ++
    (Fall.S187.C003.current ++
    ([0x41d070a029140500d702851454368212f015080] ++
    ([0x41d070a029140500d602851454368212f055080] ++
    ([0x41d0702128148500d7028514543682117015088] ++
    (Fall.S187.C007.current ++
    ([0x41d0702128148500d6028514543682117055088] ++
    (Fall.S187.C009.current ++
    ([0x41d0702128148500d6028514543682117845088] ++
    ([0x41d0702128148500d7028514543682117805088] ++
    (Fall.S187.C012.current ++
    ([0x415050a029140520d70285145437821ab015080] ++
    (Fall.S187.C014.current ++
    ([0x4150702028140500d7028514543782168805f08] ++
    (Fall.S187.C016.current ++
    ([0x4154702128148500d702851454268015702b050] ++
    (Fall.S187.C018.current ++
    ([0x4150702128148500d702851454268015782b050] ++
    (Fall.S187.C020.current ++
    ([0x41d0302128148500d7028515543682103805588] ++
    (Fall.S187.C022.current ++
    ([0x61d8312128140500d7028515540258148905510] ++
    (Fall.S187.C024.current ++
    ([0x61d8312128140500d70285155402d0148901710] ++
    (Fall.S187.C026.current ++
    ([0x61d8312128140500d7028515540854043905508] ++
    (Fall.S187.C028.current ++
    ([0x6158312128150500d702850054351114b805508] ++
    (Fall.S187.C030.current ++
    ([0x4154312128150500d702850054329115f04a030] ++
    Fall.S187.C032.current)))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S187.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S187.C000.done
    (app Heavy.R383146.done
    (app Heavy.R383147.done
    (app Fall.S187.C003.done
    (app Heavy.R383151.done
    (app Heavy.R383152.done
    (app Heavy.R383154.done
    (app Fall.S187.C007.done
    (app Heavy.R383160.done
    (app Fall.S187.C009.done
    (app Heavy.R383163.done
    (app Heavy.R383164.done
    (app Fall.S187.C012.done
    (app Heavy.R383188.done
    (app Fall.S187.C014.done
    (app Heavy.R383221.done
    (app Fall.S187.C016.done
    (app Heavy.R383246.done
    (app Fall.S187.C018.done
    (app Heavy.R383250.done
    (app Fall.S187.C020.done
    (app Heavy.R383993.done
    (app Fall.S187.C022.done
    (app Heavy.R384287.done
    (app Fall.S187.C024.done
    (app Heavy.R384289.done
    (app Fall.S187.C026.done
    (app Heavy.R384306.done
    (app Fall.S187.C028.done
    (app Heavy.R384661.done
    (app Fall.S187.C030.done
    (app Heavy.R384932.done
    Fall.S187.C032.done))))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S187
