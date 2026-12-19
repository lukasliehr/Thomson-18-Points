import T18.DeleteJoin
import T18.DeleteSeg.S171
import T18.DeleteFall.S171.C000
import T18.DeleteHeavy.S171.R350323
import T18.DeleteFall.S171.C002
import T18.DeleteHeavy.S171.R350407
import T18.DeleteFall.S171.C004
import T18.DeleteHeavy.S171.R350435
import T18.DeleteFall.S171.C006
import T18.DeleteHeavy.S171.R351070
import T18.DeleteFall.S171.C008
import T18.DeleteHeavy.S171.R352034
import T18.DeleteFall.S171.C010
import T18.DeleteHeavy.S171.R352084
import T18.DeleteFall.S171.C012
import T18.DeleteHeavy.S171.R352098
import T18.DeleteFall.S171.C014
import T18.DeleteHeavy.S171.R352238
import T18.DeleteFall.S171.C016

/-! The deferred roots of forest segment 171 are solved: 17 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S171
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S171.todo =
    (Fall.S171.C000.current ++
    ([0x4150512228150420e01d70142837801ab015540] ++
    (Fall.S171.C002.current ++
    ([0x4150502228150420e01d70142837811ab015540] ++
    (Fall.S171.C004.current ++
    ([0x4150702228150400e01d7014283781168405f08] ++
    (Fall.S171.C006.current ++
    ([0x615c10a029140420e01d7014a850506a811ab00] ++
    (Fall.S171.C008.current ++
    ([0x4158302328158420e01d7014a82540648115540] ++
    (Fall.S171.C010.current ++
    ([0x6158302228150400e01d7014a8354012b405548] ++
    (Fall.S171.C012.current ++
    ([0x6158302328150400e01d7014a8354015a401708] ++
    (Fall.S171.C014.current ++
    ([0x415430a228150400e01d7014a8374102b013508] ++
    Fall.S171.C016.current)))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S171.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S171.C000.done
    (app Heavy.R350323.done
    (app Fall.S171.C002.done
    (app Heavy.R350407.done
    (app Fall.S171.C004.done
    (app Heavy.R350435.done
    (app Fall.S171.C006.done
    (app Heavy.R351070.done
    (app Fall.S171.C008.done
    (app Heavy.R352034.done
    (app Fall.S171.C010.done
    (app Heavy.R352084.done
    (app Fall.S171.C012.done
    (app Heavy.R352098.done
    (app Fall.S171.C014.done
    (app Heavy.R352238.done
    Fall.S171.C016.done))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S171
