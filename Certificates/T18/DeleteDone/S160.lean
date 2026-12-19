import T18.DeleteJoin
import T18.DeleteSeg.S160
import T18.DeleteHeavy.S160.R327685
import T18.DeleteFall.S160.C001
import T18.DeleteHeavy.S160.R327704
import T18.DeleteFall.S160.C003
import T18.DeleteHeavy.S160.R327739
import T18.DeleteFall.S160.C005
import T18.DeleteHeavy.S160.R327762
import T18.DeleteFall.S160.C007
import T18.DeleteHeavy.S160.R327771
import T18.DeleteHeavy.S160.R327772
import T18.DeleteFall.S160.C010
import T18.DeleteHeavy.S160.R327774
import T18.DeleteHeavy.S160.R327775
import T18.DeleteHeavy.S160.R327777
import T18.DeleteFall.S160.C014
import T18.DeleteHeavy.S160.R327795
import T18.DeleteFall.S160.C016
import T18.DeleteHeavy.S160.R328070
import T18.DeleteHeavy.S160.R328071
import T18.DeleteHeavy.S160.R328073
import T18.DeleteFall.S160.C020
import T18.DeleteHeavy.S160.R328493
import T18.DeleteFall.S160.C022

/-! The deferred roots of forest segment 160 are solved: 23 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S160
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S160.todo =
    ([0x5118112121148520a8aa8549c0274015c1260a0] ++
    (Fall.S160.C001.current ++
    ([0x5118112121148520a8aa854dc1278012c003418] ++
    (Fall.S160.C003.current ++
    ([0x5118312100148520a82a854d8127a012511a8a0] ++
    (Fall.S160.C005.current ++
    ([0x5118312120148520a8aa854dc126a012100a518] ++
    (Fall.S160.C007.current ++
    ([0x5108312120148520a8aa8545c122a85a114c030] ++
    ([0x5118312120148520a8aa854dc120285a1145410] ++
    (Fall.S160.C010.current ++
    ([0x5118312120148520a8aa854dc120205a5145410] ++
    ([0x5118312120148520a8aa854dc126a01a1100518] ++
    ([0x5118312120148520a8aa854dc126a01a1008518] ++
    (Fall.S160.C014.current ++
    ([0x5158312120148520a8aa8549c022a8260a58110] ++
    (Fall.S160.C016.current ++
    ([0x5150112020148520a8aa854de10d50455058108] ++
    ([0x5150112020148520a8aa854de10d50454058508] ++
    ([0x5950112020148520a8aa854de10d50454050508] ++
    (Fall.S160.C020.current ++
    ([0x5150512021140520a8aa854de04d50454058408] ++
    Fall.S160.C022.current)))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S160.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Heavy.R327685.done
    (app Fall.S160.C001.done
    (app Heavy.R327704.done
    (app Fall.S160.C003.done
    (app Heavy.R327739.done
    (app Fall.S160.C005.done
    (app Heavy.R327762.done
    (app Fall.S160.C007.done
    (app Heavy.R327771.done
    (app Heavy.R327772.done
    (app Fall.S160.C010.done
    (app Heavy.R327774.done
    (app Heavy.R327775.done
    (app Heavy.R327777.done
    (app Fall.S160.C014.done
    (app Heavy.R327795.done
    (app Fall.S160.C016.done
    (app Heavy.R328070.done
    (app Heavy.R328071.done
    (app Heavy.R328073.done
    (app Fall.S160.C020.done
    (app Heavy.R328493.done
    Fall.S160.C022.done))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S160
