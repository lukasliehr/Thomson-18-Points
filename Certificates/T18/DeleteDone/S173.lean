import T18.DeleteJoin
import T18.DeleteSeg.S173
import T18.DeleteFall.S173.C000
import T18.DeleteHeavy.S173.R354990
import T18.DeleteHeavy.S173.R354991
import T18.DeleteHeavy.S173.R354992
import T18.DeleteFall.S173.C004
import T18.DeleteHeavy.S173.R355071
import T18.DeleteFall.S173.C006
import T18.DeleteHeavy.S173.R355074
import T18.DeleteFall.S173.C008
import T18.DeleteHeavy.S173.R355854
import T18.DeleteFall.S173.C010
import T18.DeleteHeavy.S173.R355862
import T18.DeleteFall.S173.C012
import T18.DeleteHeavy.S173.R355928
import T18.DeleteFall.S173.C014
import T18.DeleteHeavy.S173.R356025
import T18.DeleteHeavy.S173.R356026
import T18.DeleteFall.S173.C017
import T18.DeleteHeavy.S173.R356079
import T18.DeleteHeavy.S173.R356081
import T18.DeleteHeavy.S173.R356082
import T18.DeleteFall.S173.C021

/-! The deferred roots of forest segment 173 are solved: 22 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S173
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S173.todo =
    (Fall.S173.C000.current ++
    ([0x41d070a228150400e01d701da80158135115040] ++
    ([0x41d070a228150400e01d601da80158135155040] ++
    ([0x41d470a228150400e01d701d080158135145420] ++
    (Fall.S173.C004.current ++
    ([0x41d070a228150400a01d701da809e8150400b90] ++
    (Fall.S173.C006.current ++
    ([0x41d070a228150400a01d601da809e8550400b90] ++
    (Fall.S173.C008.current ++
    ([0x415450a229150400e01d7014680d6800b14f020] ++
    (Fall.S173.C010.current ++
    ([0x415450a229150400e01d7014680d284f0202b10] ++
    (Fall.S173.C012.current ++
    ([0x415450a228150400e01d7014680da84f0202b10] ++
    (Fall.S173.C014.current ++
    ([0x415470a228150400601d701468095811594f020] ++
    ([0x415470a228150400601d701568095811594d020] ++
    (Fall.S173.C017.current ++
    ([0x415470a228150400e01d70146809e800b14f020] ++
    ([0x415470a228150400e01d70156809e800b14d020] ++
    ([0x415470a228150400e01d70154809e800b14d420] ++
    Fall.S173.C021.current))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S173.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S173.C000.done
    (app Heavy.R354990.done
    (app Heavy.R354991.done
    (app Heavy.R354992.done
    (app Fall.S173.C004.done
    (app Heavy.R355071.done
    (app Fall.S173.C006.done
    (app Heavy.R355074.done
    (app Fall.S173.C008.done
    (app Heavy.R355854.done
    (app Fall.S173.C010.done
    (app Heavy.R355862.done
    (app Fall.S173.C012.done
    (app Heavy.R355928.done
    (app Fall.S173.C014.done
    (app Heavy.R356025.done
    (app Heavy.R356026.done
    (app Fall.S173.C017.done
    (app Heavy.R356079.done
    (app Heavy.R356081.done
    (app Heavy.R356082.done
    Fall.S173.C021.done)))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S173
