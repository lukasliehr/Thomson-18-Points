import T18.DeleteJoin
import T18.DeleteSeg.S121
import T18.DeleteFall.S121.C000
import T18.DeleteHeavy.S121.R247857
import T18.DeleteFall.S121.C002
import T18.DeleteHeavy.S121.R248175
import T18.DeleteFall.S121.C004
import T18.DeleteHeavy.S121.R248217
import T18.DeleteFall.S121.C006
import T18.DeleteHeavy.S121.R248275
import T18.DeleteFall.S121.C008
import T18.DeleteHeavy.S121.R248313
import T18.DeleteFall.S121.C010
import T18.DeleteHeavy.S121.R248331
import T18.DeleteFall.S121.C012
import T18.DeleteHeavy.S121.R248354
import T18.DeleteFall.S121.C014
import T18.DeleteHeavy.S121.R248361
import T18.DeleteFall.S121.C016
import T18.DeleteHeavy.S121.R248363
import T18.DeleteFall.S121.C018

/-! The deferred roots of forest segment 121 are solved: 19 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S121
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S121.todo =
    (Fall.S121.C000.current ++
    ([0x4990112022148540a40eaa8da02d50541805508] ++
    (Fall.S121.C002.current ++
    ([0x49d411a023140540a00eaa8da00d2002d100b88] ++
    (Fall.S121.C004.current ++
    ([0x49d411a022140540a00eaa8da00da002d100b88] ++
    (Fall.S121.C006.current ++
    ([0x49d431a023140540a00eaa8da0005c125102818] ++
    (Fall.S121.C008.current ++
    ([0x49d431a022140540a00eaa8da00160134100f90] ++
    (Fall.S121.C010.current ++
    ([0x49d431a023140540a00eaa8da0096000b800d18] ++
    (Fall.S121.C012.current ++
    ([0x49d431a022140540a00ea08da009e00aa400f90] ++
    (Fall.S121.C014.current ++
    ([0x49d431a022140540a00eaa8da009e0007900a18] ++
    (Fall.S121.C016.current ++
    ([0x49d431a022140540a00eaa8da009c000f801c18] ++
    Fall.S121.C018.current)))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S121.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S121.C000.done
    (app Heavy.R247857.done
    (app Fall.S121.C002.done
    (app Heavy.R248175.done
    (app Fall.S121.C004.done
    (app Heavy.R248217.done
    (app Fall.S121.C006.done
    (app Heavy.R248275.done
    (app Fall.S121.C008.done
    (app Heavy.R248313.done
    (app Fall.S121.C010.done
    (app Heavy.R248331.done
    (app Fall.S121.C012.done
    (app Heavy.R248354.done
    (app Fall.S121.C014.done
    (app Heavy.R248361.done
    (app Fall.S121.C016.done
    (app Heavy.R248363.done
    Fall.S121.C018.done))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S121
