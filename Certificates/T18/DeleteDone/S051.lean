import T18.DeleteJoin
import T18.DeleteSeg.S051
import T18.DeleteFall.S051.C000
import T18.DeleteHeavy.S051.R104468
import T18.DeleteFall.S051.C002
import T18.DeleteHeavy.S051.R104470
import T18.DeleteHeavy.S051.R104494
import T18.DeleteHeavy.S051.R104495
import T18.DeleteFall.S051.C006
import T18.DeleteHeavy.S051.R104497
import T18.DeleteHeavy.S051.R104498
import T18.DeleteFall.S051.C009
import T18.DeleteHeavy.S051.R104500
import T18.DeleteFall.S051.C011
import T18.DeleteHeavy.S051.R104537
import T18.DeleteHeavy.S051.R104540
import T18.DeleteHeavy.S051.R104541
import T18.DeleteHeavy.S051.R104542
import T18.DeleteFall.S051.C016
import T18.DeleteHeavy.S051.R104547
import T18.DeleteFall.S051.C018
import T18.DeleteHeavy.S051.R104553
import T18.DeleteFall.S051.C020
import T18.DeleteHeavy.S051.R104571
import T18.DeleteHeavy.S051.R104576
import T18.DeleteFall.S051.C023
import T18.DeleteHeavy.S051.R104586
import T18.DeleteHeavy.S051.R104593
import T18.DeleteFall.S051.C026
import T18.DeleteHeavy.S051.R104617
import T18.DeleteHeavy.S051.R104618
import T18.DeleteHeavy.S051.R104624
import T18.DeleteHeavy.S051.R104625
import T18.DeleteFall.S051.C031
import T18.DeleteHeavy.S051.R104641
import T18.DeleteHeavy.S051.R104662
import T18.DeleteFall.S051.C034
import T18.DeleteHeavy.S051.R105388
import T18.DeleteFall.S051.C036
import T18.DeleteHeavy.S051.R105504
import T18.DeleteFall.S051.C038

/-! The deferred roots of forest segment 51 are solved: 39 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S051
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S051.todo =
    (Fall.S051.C000.current ++
    ([0x5158312120108500ac0a854c854c284aa24d410] ++
    (Fall.S051.C002.current ++
    ([0x5158312120108500ac0a854c856c084aa245510] ++
    ([0x5118312120108500ac0a854c8549a84aa24f010] ++
    ([0x5118312120108500ac0a854c8549284aa24f410] ++
    (Fall.S051.C006.current ++
    ([0x5118312120108500ac0a854c854d284aa24d410] ++
    ([0x5118312120108500ac0a854c854d084aa24d510] ++
    (Fall.S051.C009.current ++
    ([0x5118312120108500ac0a854c856d084aa245510] ++
    (Fall.S051.C011.current ++
    ([0x5118312120108520ac0a854c8522a85a114aa20] ++
    ([0x5118112120108520ac0a854c8522a85a914aa20] ++
    ([0x5118112120108520ac0a854c852aa85a814aa20] ++
    ([0x5118112020108520ac0a854c852aa85aa14aa20] ++
    (Fall.S051.C016.current ++
    ([0x5918112020108520ac0a854c852aa85aa04aa20] ++
    (Fall.S051.C018.current ++
    ([0x5958112020100520ac0a854c852aa81aa84aa20] ++
    (Fall.S051.C020.current ++
    ([0x5118312120108520ac0a854c8526a81a114aa20] ++
    ([0x5118112120108520ac0a854c8526a81a914aa20] ++
    (Fall.S051.C023.current ++
    ([0x5158112020100520ac0a854c852ea81aa84aa20] ++
    ([0x5158312120108520ac0a854c8526a04aa218510] ++
    (Fall.S051.C026.current ++
    ([0x5118312120108520ac0a854c8526a04aa21a510] ++
    ([0x5118312120108520ac0a854c8527a04aa212510] ++
    ([0x5118112120108520ac0a854c8526a04aa21ad10] ++
    ([0x5118112120108520ac0a854c8527404aa215d10] ++
    (Fall.S051.C031.current ++
    ([0x511c11a021100520ac0a854c85274014a94aa20] ++
    ([0x511c11a021100520ac0a854c852a144aa24aa10] ++
    (Fall.S051.C034.current ++
    ([0x5914502220110500ac0a854de0caa80aa858088] ++
    (Fall.S051.C036.current ++
    ([0x5110502320118520ac0a854de0a6a012900a518] ++
    Fall.S051.C038.current)))))))))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S051.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S051.C000.done
    (app Heavy.R104468.done
    (app Fall.S051.C002.done
    (app Heavy.R104470.done
    (app Heavy.R104494.done
    (app Heavy.R104495.done
    (app Fall.S051.C006.done
    (app Heavy.R104497.done
    (app Heavy.R104498.done
    (app Fall.S051.C009.done
    (app Heavy.R104500.done
    (app Fall.S051.C011.done
    (app Heavy.R104537.done
    (app Heavy.R104540.done
    (app Heavy.R104541.done
    (app Heavy.R104542.done
    (app Fall.S051.C016.done
    (app Heavy.R104547.done
    (app Fall.S051.C018.done
    (app Heavy.R104553.done
    (app Fall.S051.C020.done
    (app Heavy.R104571.done
    (app Heavy.R104576.done
    (app Fall.S051.C023.done
    (app Heavy.R104586.done
    (app Heavy.R104593.done
    (app Fall.S051.C026.done
    (app Heavy.R104617.done
    (app Heavy.R104618.done
    (app Heavy.R104624.done
    (app Heavy.R104625.done
    (app Fall.S051.C031.done
    (app Heavy.R104641.done
    (app Heavy.R104662.done
    (app Fall.S051.C034.done
    (app Heavy.R105388.done
    (app Fall.S051.C036.done
    (app Heavy.R105504.done
    Fall.S051.C038.done))))))))))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S051
