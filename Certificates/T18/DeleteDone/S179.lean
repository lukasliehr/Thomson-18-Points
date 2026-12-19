import T18.DeleteJoin
import T18.DeleteSeg.S179
import T18.DeleteFall.S179.C000
import T18.DeleteHeavy.S179.R366784
import T18.DeleteFall.S179.C002
import T18.DeleteHeavy.S179.R366925
import T18.DeleteFall.S179.C004
import T18.DeleteHeavy.S179.R366963
import T18.DeleteFall.S179.C006
import T18.DeleteHeavy.S179.R368021
import T18.DeleteHeavy.S179.R368022
import T18.DeleteFall.S179.C009
import T18.DeleteHeavy.S179.R368231
import T18.DeleteFall.S179.C011
import T18.DeleteHeavy.S179.R368234
import T18.DeleteFall.S179.C013
import T18.DeleteHeavy.S179.R368294
import T18.DeleteFall.S179.C015
import T18.DeleteHeavy.S179.R368322
import T18.DeleteFall.S179.C017

/-! The deferred roots of forest segment 179 are solved: 18 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S179
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S179.todo =
    (Fall.S179.C000.current ++
    ([0x491410a229150420e01e850150344165055ab00] ++
    (Fall.S179.C002.current ++
    ([0x495430a228150400e01e850150268113f021870] ++
    (Fall.S179.C004.current ++
    ([0x491411a229150420e01e850550368158100ab08] ++
    (Fall.S179.C006.current ++
    ([0x491411a229150420e01e8509e02c0823820ab10] ++
    ([0x491411a229150420e01e8509c02c0827820ab10] ++
    (Fall.S179.C009.current ++
    ([0x4910102228150420e01e8509c02d58555027860] ++
    (Fall.S179.C011.current ++
    ([0x491410a229150420e01e8509c02c0827860ab10] ++
    (Fall.S179.C013.current ++
    ([0x491451a229150420e01e8509c0138158100ab08] ++
    (Fall.S179.C015.current ++
    ([0x491450a229150420e01e8509c0138358100ab08] ++
    Fall.S179.C017.current))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S179.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S179.C000.done
    (app Heavy.R366784.done
    (app Fall.S179.C002.done
    (app Heavy.R366925.done
    (app Fall.S179.C004.done
    (app Heavy.R366963.done
    (app Fall.S179.C006.done
    (app Heavy.R368021.done
    (app Heavy.R368022.done
    (app Fall.S179.C009.done
    (app Heavy.R368231.done
    (app Fall.S179.C011.done
    (app Heavy.R368234.done
    (app Fall.S179.C013.done
    (app Heavy.R368294.done
    (app Fall.S179.C015.done
    (app Heavy.R368322.done
    Fall.S179.C017.done)))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S179
