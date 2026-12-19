import T18.DeleteJoin
import T18.DeleteSeg.S048
import T18.DeleteFall.S048.C000
import T18.DeleteHeavy.S048.R98305
import T18.DeleteHeavy.S048.R98306
import T18.DeleteFall.S048.C003
import T18.DeleteHeavy.S048.R98388
import T18.DeleteFall.S048.C005
import T18.DeleteHeavy.S048.R98390
import T18.DeleteFall.S048.C007
import T18.DeleteHeavy.S048.R98621
import T18.DeleteFall.S048.C009
import T18.DeleteHeavy.S048.R98675
import T18.DeleteFall.S048.C011
import T18.DeleteHeavy.S048.R98681
import T18.DeleteFall.S048.C013
import T18.DeleteHeavy.S048.R98685
import T18.DeleteHeavy.S048.R98686
import T18.DeleteFall.S048.C016
import T18.DeleteHeavy.S048.R98700
import T18.DeleteFall.S048.C018
import T18.DeleteHeavy.S048.R98704
import T18.DeleteHeavy.S048.R98705
import T18.DeleteFall.S048.C021
import T18.DeleteHeavy.S048.R99204
import T18.DeleteFall.S048.C023
import T18.DeleteHeavy.S048.R99207
import T18.DeleteHeavy.S048.R99208
import T18.DeleteFall.S048.C026
import T18.DeleteHeavy.S048.R99214
import T18.DeleteFall.S048.C028
import T18.DeleteHeavy.S048.R99223
import T18.DeleteHeavy.S048.R99224
import T18.DeleteFall.S048.C031

/-! The deferred roots of forest segment 48 are solved: 32 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S048
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S048.todo =
    (Fall.S048.C000.current ++
    ([0x5158112021100520a40a855c852ea01aa84aa20] ++
    ([0x5158112021100520a40a855c812ea01aa84aaa0] ++
    (Fall.S048.C003.current ++
    ([0x5118112021108520a40a855c8127a012e14aaa0] ++
    (Fall.S048.C005.current ++
    ([0x5118112021108520a40a855d8127a012e10aaa0] ++
    (Fall.S048.C007.current ++
    ([0x5118112021108520a40a8554952ab04e824aa10] ++
    (Fall.S048.C009.current ++
    ([0x5118112021108520a40a855c8527c04aa211e10] ++
    (Fall.S048.C011.current ++
    ([0x5118112021108520a40a855c812ab04aaa4aa10] ++
    (Fall.S048.C013.current ++
    ([0x5118112021108520a40a855c8127c04aaa11e10] ++
    ([0x5118112021108520a40a855c8127404aaa15e10] ++
    (Fall.S048.C016.current ++
    ([0x5118112021108520a40a855d812ab00aaa4aa10] ++
    (Fall.S048.C018.current ++
    ([0x5118112021108520a40a855d8127c00aaa11e10] ++
    ([0x5118112021108520a40a855d8127400aaa15e10] ++
    (Fall.S048.C021.current ++
    ([0x511c11a021100520a40a855c852a544aa24a810] ++
    (Fall.S048.C023.current ++
    ([0x511c11a021100520a40a855c852e144aa20aa10] ++
    ([0x511c11a021100520a40a855c852e044aa20aa90] ++
    (Fall.S048.C026.current ++
    ([0x511c11a021100520a40a855c812e144aaa0aa10] ++
    (Fall.S048.C028.current ++
    ([0x511c11a021100520a40a855d812a540aaa4a810] ++
    ([0x511c11a021100520a40a855d812a140aaa4aa10] ++
    Fall.S048.C031.current))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S048.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S048.C000.done
    (app Heavy.R98305.done
    (app Heavy.R98306.done
    (app Fall.S048.C003.done
    (app Heavy.R98388.done
    (app Fall.S048.C005.done
    (app Heavy.R98390.done
    (app Fall.S048.C007.done
    (app Heavy.R98621.done
    (app Fall.S048.C009.done
    (app Heavy.R98675.done
    (app Fall.S048.C011.done
    (app Heavy.R98681.done
    (app Fall.S048.C013.done
    (app Heavy.R98685.done
    (app Heavy.R98686.done
    (app Fall.S048.C016.done
    (app Heavy.R98700.done
    (app Fall.S048.C018.done
    (app Heavy.R98704.done
    (app Heavy.R98705.done
    (app Fall.S048.C021.done
    (app Heavy.R99204.done
    (app Fall.S048.C023.done
    (app Heavy.R99207.done
    (app Heavy.R99208.done
    (app Fall.S048.C026.done
    (app Heavy.R99214.done
    (app Fall.S048.C028.done
    (app Heavy.R99223.done
    (app Heavy.R99224.done
    Fall.S048.C031.done)))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S048
