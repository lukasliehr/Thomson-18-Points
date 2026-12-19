import T18.DeleteJoin
import T18.DeleteSeg.S161
import T18.DeleteFall.S161.C000
import T18.DeleteHeavy.S161.R330455
import T18.DeleteFall.S161.C002
import T18.DeleteHeavy.S161.R330547
import T18.DeleteFall.S161.C004
import T18.DeleteHeavy.S161.R330563
import T18.DeleteHeavy.S161.R330564
import T18.DeleteHeavy.S161.R330565
import T18.DeleteFall.S161.C008
import T18.DeleteHeavy.S161.R330583
import T18.DeleteFall.S161.C010
import T18.DeleteHeavy.S161.R330606
import T18.DeleteHeavy.S161.R330607
import T18.DeleteHeavy.S161.R330608
import T18.DeleteHeavy.S161.R330609
import T18.DeleteHeavy.S161.R330610
import T18.DeleteHeavy.S161.R330612
import T18.DeleteFall.S161.C017
import T18.DeleteHeavy.S161.R330653
import T18.DeleteFall.S161.C019
import T18.DeleteHeavy.S161.R330682
import T18.DeleteFall.S161.C021
import T18.DeleteHeavy.S161.R330685
import T18.DeleteFall.S161.C023
import T18.DeleteHeavy.S161.R331282
import T18.DeleteFall.S161.C025
import T18.DeleteHeavy.S161.R331301
import T18.DeleteFall.S161.C027
import T18.DeleteHeavy.S161.R331321
import T18.DeleteFall.S161.C029
import T18.DeleteHeavy.S161.R331355
import T18.DeleteFall.S161.C031
import T18.DeleteHeavy.S161.R331384
import T18.DeleteFall.S161.C033
import T18.DeleteHeavy.S161.R331387
import T18.DeleteFall.S161.C035
import T18.DeleteHeavy.S161.R331435
import T18.DeleteFall.S161.C037
import T18.DeleteHeavy.S161.R331447
import T18.DeleteFall.S161.C039
import T18.DeleteHeavy.S161.R331457
import T18.DeleteFall.S161.C041

/-! The deferred roots of forest segment 161 are solved: 42 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S161
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S161.todo =
    (Fall.S161.C000.current ++
    ([0x7958102020148520a0aa95554134011aa055500] ++
    (Fall.S161.C002.current ++
    ([0x7198102021148520a0aa9055410d505d4105540] ++
    (Fall.S161.C004.current ++
    ([0x7198102021148520a0aa9555412550452111608] ++
    ([0x7198102021148520a0aa9055412550556105540] ++
    ([0x799c102020148520a0aa9555412540155050a10] ++
    (Fall.S161.C008.current ++
    ([0x7198102021148520a0aa955541225015614a810] ++
    (Fall.S161.C010.current ++
    ([0x7198102021148520a0aa95554122d011614a810] ++
    ([0x7198102021148520a0aa955541268011600ba18] ++
    ([0x7198102021148520a0aa9555412700116007a18] ++
    ([0x7198102021148520a0aa9555412740116005a18] ++
    ([0x719810a021148520a0aa905541268005541ba10] ++
    ([0x719810a021148520a0aa955541270015a006818] ++
    (Fall.S161.C017.current ++
    ([0x7198102121148520a0aa955541278011c003818] ++
    (Fall.S161.C019.current ++
    ([0x7198102121148520a0aa95554126801ac009418] ++
    (Fall.S161.C021.current ++
    ([0x7198102121148520a0aa955541268012c00b418] ++
    (Fall.S161.C023.current ++
    ([0x7118102021148520a0aa955d410d504d4018418] ++
    (Fall.S161.C025.current ++
    ([0x711810a021148520a0aa955d41225015214a810] ++
    (Fall.S161.C027.current ++
    ([0x7118102021148520a0aa955d41268011600ba18] ++
    (Fall.S161.C029.current ++
    ([0x7118102121148520a0aa955d41278011c003818] ++
    (Fall.S161.C031.current ++
    ([0x7118102121148520a0aa955d4126801ac009418] ++
    (Fall.S161.C033.current ++
    ([0x7118102121148520a0aa955d41268012c00b418] ++
    (Fall.S161.C035.current ++
    ([0x7118302121148520a0aa905d41268005541b410] ++
    (Fall.S161.C037.current ++
    ([0x7118302120148520a0aa905d41268005541b510] ++
    (Fall.S161.C039.current ++
    ([0x7158302120148520a0aa905d412680195105540] ++
    Fall.S161.C041.current))))))))))))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S161.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S161.C000.done
    (app Heavy.R330455.done
    (app Fall.S161.C002.done
    (app Heavy.R330547.done
    (app Fall.S161.C004.done
    (app Heavy.R330563.done
    (app Heavy.R330564.done
    (app Heavy.R330565.done
    (app Fall.S161.C008.done
    (app Heavy.R330583.done
    (app Fall.S161.C010.done
    (app Heavy.R330606.done
    (app Heavy.R330607.done
    (app Heavy.R330608.done
    (app Heavy.R330609.done
    (app Heavy.R330610.done
    (app Heavy.R330612.done
    (app Fall.S161.C017.done
    (app Heavy.R330653.done
    (app Fall.S161.C019.done
    (app Heavy.R330682.done
    (app Fall.S161.C021.done
    (app Heavy.R330685.done
    (app Fall.S161.C023.done
    (app Heavy.R331282.done
    (app Fall.S161.C025.done
    (app Heavy.R331301.done
    (app Fall.S161.C027.done
    (app Heavy.R331321.done
    (app Fall.S161.C029.done
    (app Heavy.R331355.done
    (app Fall.S161.C031.done
    (app Heavy.R331384.done
    (app Fall.S161.C033.done
    (app Heavy.R331387.done
    (app Fall.S161.C035.done
    (app Heavy.R331435.done
    (app Fall.S161.C037.done
    (app Heavy.R331447.done
    (app Fall.S161.C039.done
    (app Heavy.R331457.done
    Fall.S161.C041.done)))))))))))))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S161
