import T18.DeleteJoin
import T18.DeleteSeg.S113
import T18.DeleteFall.S113.C000
import T18.DeleteHeavy.S113.R232059
import T18.DeleteFall.S113.C002
import T18.DeleteHeavy.S113.R232174
import T18.DeleteFall.S113.C004
import T18.DeleteHeavy.S113.R232342
import T18.DeleteFall.S113.C006
import T18.DeleteHeavy.S113.R232349
import T18.DeleteFall.S113.C008
import T18.DeleteHeavy.S113.R232355
import T18.DeleteFall.S113.C010
import T18.DeleteHeavy.S113.R232462
import T18.DeleteFall.S113.C012
import T18.DeleteHeavy.S113.R232465
import T18.DeleteHeavy.S113.R232466
import T18.DeleteHeavy.S113.R232468
import T18.DeleteFall.S113.C016
import T18.DeleteHeavy.S113.R232473
import T18.DeleteFall.S113.C018
import T18.DeleteHeavy.S113.R232477
import T18.DeleteFall.S113.C020
import T18.DeleteHeavy.S113.R232479
import T18.DeleteFall.S113.C022
import T18.DeleteHeavy.S113.R232626
import T18.DeleteFall.S113.C024
import T18.DeleteHeavy.S113.R232825
import T18.DeleteFall.S113.C026
import T18.DeleteHeavy.S113.R232827
import T18.DeleteFall.S113.C028
import T18.DeleteHeavy.S113.R232832
import T18.DeleteFall.S113.C030
import T18.DeleteHeavy.S113.R232834
import T18.DeleteFall.S113.C032

/-! The deferred roots of forest segment 113 are solved: 33 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S113
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S113.todo =
    (Fall.S113.C000.current ++
    ([0x49d430a020140500a00eaa9d0a015c135145420] ++
    (Fall.S113.C002.current ++
    ([0x49d4302020140500a00eaa9d02017c174145520] ++
    (Fall.S113.C004.current ++
    ([0x49d430a020140500a00eaa9d0a09e0454200f90] ++
    (Fall.S113.C006.current ++
    ([0x49d430a020140500a00eaa9d0209e0455200f90] ++
    (Fall.S113.C008.current ++
    ([0x49d430a020140500a00eaa9d8209e0055200f90] ++
    (Fall.S113.C010.current ++
    ([0x49d4302020140500a00eaa9d0a0b54454205590] ++
    (Fall.S113.C012.current ++
    ([0x49d4302020140500a00eaa9d0a0bd0454201790] ++
    ([0x49d4302020140500a00eaa9d0a0bc0454201f90] ++
    ([0x49d4302020140500a00eaa9d0a0be0454200f90] ++
    (Fall.S113.C016.current ++
    ([0x49d4302020140500a00eaa9d020b54455205590] ++
    (Fall.S113.C018.current ++
    ([0x49d4302020140500a00eaa9d020bc0455201f90] ++
    (Fall.S113.C020.current ++
    ([0x49d4302020140500a00eaa9d020be0455200f90] ++
    (Fall.S113.C022.current ++
    ([0x49d4302120140500a00eaa9d02007c15c145520] ++
    (Fall.S113.C024.current ++
    ([0x49d4302120140500a00eaa9d0a0a54454205590] ++
    (Fall.S113.C026.current ++
    ([0x49d4302120140500a00eaa9d0a0ad0454201790] ++
    (Fall.S113.C028.current ++
    ([0x49d4302120140500a00eaa9d020a54455205590] ++
    (Fall.S113.C030.current ++
    ([0x49d4302120140500a00eaa9d020ad0455201790] ++
    Fall.S113.C032.current)))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S113.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S113.C000.done
    (app Heavy.R232059.done
    (app Fall.S113.C002.done
    (app Heavy.R232174.done
    (app Fall.S113.C004.done
    (app Heavy.R232342.done
    (app Fall.S113.C006.done
    (app Heavy.R232349.done
    (app Fall.S113.C008.done
    (app Heavy.R232355.done
    (app Fall.S113.C010.done
    (app Heavy.R232462.done
    (app Fall.S113.C012.done
    (app Heavy.R232465.done
    (app Heavy.R232466.done
    (app Heavy.R232468.done
    (app Fall.S113.C016.done
    (app Heavy.R232473.done
    (app Fall.S113.C018.done
    (app Heavy.R232477.done
    (app Fall.S113.C020.done
    (app Heavy.R232479.done
    (app Fall.S113.C022.done
    (app Heavy.R232626.done
    (app Fall.S113.C024.done
    (app Heavy.R232825.done
    (app Fall.S113.C026.done
    (app Heavy.R232827.done
    (app Fall.S113.C028.done
    (app Heavy.R232832.done
    (app Fall.S113.C030.done
    (app Heavy.R232834.done
    Fall.S113.C032.done))))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S113
