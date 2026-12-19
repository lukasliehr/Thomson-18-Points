import T18.DeleteJoin
import T18.DeleteSeg.S193
import T18.DeleteFall.S193.C000
import T18.DeleteHeavy.S193.R395358
import T18.DeleteHeavy.S193.R395360
import T18.DeleteHeavy.S193.R395361
import T18.DeleteFall.S193.C004
import T18.DeleteHeavy.S193.R395864
import T18.DeleteFall.S193.C006
import T18.DeleteHeavy.S193.R396077
import T18.DeleteFall.S193.C008
import T18.DeleteHeavy.S193.R396166
import T18.DeleteFall.S193.C010
import T18.DeleteHeavy.S193.R396193
import T18.DeleteFall.S193.C012
import T18.DeleteHeavy.S193.R396238
import T18.DeleteFall.S193.C014
import T18.DeleteHeavy.S193.R396313
import T18.DeleteFall.S193.C016
import T18.DeleteHeavy.S193.R396339
import T18.DeleteHeavy.S193.R396340
import T18.DeleteHeavy.S193.R396342
import T18.DeleteHeavy.S193.R396351
import T18.DeleteFall.S193.C021
import T18.DeleteHeavy.S193.R396462
import T18.DeleteFall.S193.C023

/-! The deferred roots of forest segment 193 are solved: 24 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S193
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S193.todo =
    (Fall.S193.C000.current ++
    ([0x4110502228158520d302950dc08d50155818098] ++
    ([0x4150502228158520d702950dc08d50055810188] ++
    ([0x4150502228150520d702950dc08d50155810310] ++
    (Fall.S193.C004.current ++
    ([0x61d430a020140400d70380100ed55013f045460] ++
    (Fall.S193.C006.current ++
    ([0x61d450a220150400d70380100e8dc0454601f10] ++
    (Fall.S193.C008.current ++
    ([0x61d0702128140500d7039514540254108905710] ++
    (Fall.S193.C010.current ++
    ([0x61d430a020140400d701951554503a138001f08] ++
    (Fall.S193.C012.current ++
    ([0x61d430a028140500d703151554700213a001708] ++
    (Fall.S193.C014.current ++
    ([0x61d430a028140500d70395150409c00aa201f10] ++
    (Fall.S193.C016.current ++
    ([0x61d0302128140500d7039515540254108905710] ++
    ([0x61d0302128140500d70395155402d4108901710] ++
    ([0x61d0302128040500d7039115540ad4017105448] ++
    ([0x61d0302128048500d70391155400b8152905450] ++
    (Fall.S193.C021.current ++
    ([0x615430a028140500d703951d04017813410aa20] ++
    Fall.S193.C023.current))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S193.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S193.C000.done
    (app Heavy.R395358.done
    (app Heavy.R395360.done
    (app Heavy.R395361.done
    (app Fall.S193.C004.done
    (app Heavy.R395864.done
    (app Fall.S193.C006.done
    (app Heavy.R396077.done
    (app Fall.S193.C008.done
    (app Heavy.R396166.done
    (app Fall.S193.C010.done
    (app Heavy.R396193.done
    (app Fall.S193.C012.done
    (app Heavy.R396238.done
    (app Fall.S193.C014.done
    (app Heavy.R396313.done
    (app Fall.S193.C016.done
    (app Heavy.R396339.done
    (app Heavy.R396340.done
    (app Heavy.R396342.done
    (app Heavy.R396351.done
    (app Fall.S193.C021.done
    (app Heavy.R396462.done
    Fall.S193.C023.done)))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S193
