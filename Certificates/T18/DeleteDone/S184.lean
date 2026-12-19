import T18.DeleteJoin
import T18.DeleteSeg.S184
import T18.DeleteFall.S184.C000
import T18.DeleteHeavy.S184.R377089
import T18.DeleteHeavy.S184.R377100
import T18.DeleteHeavy.S184.R377103
import T18.DeleteFall.S184.C004
import T18.DeleteHeavy.S184.R377197
import T18.DeleteFall.S184.C006
import T18.DeleteHeavy.S184.R377263
import T18.DeleteFall.S184.C008
import T18.DeleteHeavy.S184.R377284
import T18.DeleteFall.S184.C010
import T18.DeleteHeavy.S184.R377449
import T18.DeleteFall.S184.C012
import T18.DeleteHeavy.S184.R377478
import T18.DeleteHeavy.S184.R377479
import T18.DeleteHeavy.S184.R377485
import T18.DeleteFall.S184.C016
import T18.DeleteHeavy.S184.R377821
import T18.DeleteFall.S184.C018
import T18.DeleteHeavy.S184.R377831
import T18.DeleteFall.S184.C020
import T18.DeleteHeavy.S184.R377833
import T18.DeleteHeavy.S184.R377834
import T18.DeleteHeavy.S184.R377835
import T18.DeleteFall.S184.C024
import T18.DeleteHeavy.S184.R378012
import T18.DeleteFall.S184.C026
import T18.DeleteHeavy.S184.R378147
import T18.DeleteFall.S184.C028
import T18.DeleteHeavy.S184.R378843
import T18.DeleteFall.S184.C030

/-! The deferred roots of forest segment 184 are solved: 31 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S184
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S184.todo =
    (Fall.S184.C000.current ++
    ([0x695430a028150400a01f950154341113d000b88] ++
    ([0x695430a128150400a01f950154341111d000b88] ++
    ([0x6954302128150400a01f950154341115d000b88] ++
    (Fall.S184.C004.current ++
    ([0x6990102128158420601f9505542d40551001588] ++
    (Fall.S184.C006.current ++
    ([0x699410a028150420201f9505542d40115810b90] ++
    (Fall.S184.C008.current ++
    ([0x699410a028150420601f9505142d580a8211580] ++
    (Fall.S184.C010.current ++
    ([0x69d4302028150400601f9505540b40015805b18] ++
    (Fall.S184.C012.current ++
    ([0x69d430a128150400601f81055408d8015945440] ++
    ([0x69d430a128150400a01f81055408e800b945440] ++
    ([0x69d4302128150400601f8105540ad8015945440] ++
    (Fall.S184.C016.current ++
    ([0x695410a028150400a01f950d540540195100b98] ++
    (Fall.S184.C018.current ++
    ([0x695410a028150400601f950d540558181111588] ++
    (Fall.S184.C020.current ++
    ([0x695410a028150400e01f950d500558195120a20] ++
    ([0x695410a028150400a01f950d540548195100b90] ++
    ([0x695410a028150400e01f9509500558195160a20] ++
    (Fall.S184.C024.current ++
    ([0x691410a228150420601f95015034415ab011580] ++
    (Fall.S184.C026.current ++
    ([0x699410a228150420201f9505502d48115800b90] ++
    (Fall.S184.C028.current ++
    ([0x69d4702228150400601f9500360a811283015a0] ++
    Fall.S184.C030.current)))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S184.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S184.C000.done
    (app Heavy.R377089.done
    (app Heavy.R377100.done
    (app Heavy.R377103.done
    (app Fall.S184.C004.done
    (app Heavy.R377197.done
    (app Fall.S184.C006.done
    (app Heavy.R377263.done
    (app Fall.S184.C008.done
    (app Heavy.R377284.done
    (app Fall.S184.C010.done
    (app Heavy.R377449.done
    (app Fall.S184.C012.done
    (app Heavy.R377478.done
    (app Heavy.R377479.done
    (app Heavy.R377485.done
    (app Fall.S184.C016.done
    (app Heavy.R377821.done
    (app Fall.S184.C018.done
    (app Heavy.R377831.done
    (app Fall.S184.C020.done
    (app Heavy.R377833.done
    (app Heavy.R377834.done
    (app Heavy.R377835.done
    (app Fall.S184.C024.done
    (app Heavy.R378012.done
    (app Fall.S184.C026.done
    (app Heavy.R378147.done
    (app Fall.S184.C028.done
    (app Heavy.R378843.done
    Fall.S184.C030.done))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S184
