import T18.DeleteJoin
import T18.DeleteSeg.S175
import T18.DeleteFall.S175.C000
import T18.DeleteHeavy.S175.R358542
import T18.DeleteFall.S175.C002
import T18.DeleteHeavy.S175.R358559
import T18.DeleteFall.S175.C004
import T18.DeleteHeavy.S175.R359017
import T18.DeleteFall.S175.C006
import T18.DeleteHeavy.S175.R359530
import T18.DeleteFall.S175.C008
import T18.DeleteHeavy.S175.R359812
import T18.DeleteHeavy.S175.R359814
import T18.DeleteFall.S175.C011
import T18.DeleteHeavy.S175.R359817
import T18.DeleteFall.S175.C013
import T18.DeleteHeavy.S175.R359823
import T18.DeleteFall.S175.C015
import T18.DeleteHeavy.S175.R359829
import T18.DeleteFall.S175.C017
import T18.DeleteHeavy.S175.R359962
import T18.DeleteFall.S175.C019

/-! The deferred roots of forest segment 175 are solved: 20 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S175
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S175.todo =
    (Fall.S175.C000.current ++
    ([0x415070222a150400601d700de80b42015805b18] ++
    (Fall.S175.C002.current ++
    ([0x411470232a150400601d500de80ad85a0401590] ++
    (Fall.S175.C004.current ++
    ([0x415471232a150400a01d7008a0358115d000b88] ++
    (Fall.S175.C006.current ++
    ([0x415431a22a150400a01d700da0154113d000b88] ++
    (Fall.S175.C008.current ++
    ([0x415071222a150400601d700de00b42015805b18] ++
    ([0x415071222a150400a01d700de00bc200b801d18] ++
    (Fall.S175.C011.current ++
    ([0x411471a32a150400a01d500de008e85a0400b90] ++
    (Fall.S175.C013.current ++
    ([0x415071232a150400601d700de002d8148501590] ++
    (Fall.S175.C015.current ++
    ([0x411471232a150400601d500de00ad85a0401590] ++
    (Fall.S175.C017.current ++
    ([0x415431232a150400601d700cb00ad801594a820] ++
    Fall.S175.C019.current))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S175.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S175.C000.done
    (app Heavy.R358542.done
    (app Fall.S175.C002.done
    (app Heavy.R358559.done
    (app Fall.S175.C004.done
    (app Heavy.R359017.done
    (app Fall.S175.C006.done
    (app Heavy.R359530.done
    (app Fall.S175.C008.done
    (app Heavy.R359812.done
    (app Heavy.R359814.done
    (app Fall.S175.C011.done
    (app Heavy.R359817.done
    (app Fall.S175.C013.done
    (app Heavy.R359823.done
    (app Fall.S175.C015.done
    (app Heavy.R359829.done
    (app Fall.S175.C017.done
    (app Heavy.R359962.done
    Fall.S175.C019.done)))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S175
