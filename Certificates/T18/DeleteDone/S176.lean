import T18.DeleteJoin
import T18.DeleteSeg.S176
import T18.DeleteFall.S176.C000
import T18.DeleteHeavy.S176.R360639
import T18.DeleteFall.S176.C002
import T18.DeleteHeavy.S176.R361346
import T18.DeleteFall.S176.C004
import T18.DeleteHeavy.S176.R361361
import T18.DeleteFall.S176.C006
import T18.DeleteHeavy.S176.R361407
import T18.DeleteFall.S176.C008
import T18.DeleteHeavy.S176.R361434
import T18.DeleteHeavy.S176.R361436
import T18.DeleteFall.S176.C011
import T18.DeleteHeavy.S176.R361470
import T18.DeleteFall.S176.C013
import T18.DeleteHeavy.S176.R361650
import T18.DeleteFall.S176.C015
import T18.DeleteHeavy.S176.R361725
import T18.DeleteFall.S176.C017
import T18.DeleteHeavy.S176.R362273
import T18.DeleteFall.S176.C019

/-! The deferred roots of forest segment 176 are solved: 20 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S176
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S176.todo =
    (Fall.S176.C000.current ++
    ([0x495410a229140420e01e85141427001ab027850] ++
    (Fall.S176.C002.current ++
    ([0x49d450a028140400601e85145436821ab011588] ++
    (Fall.S176.C004.current ++
    ([0x49d4702128148400601e8514543682153001588] ++
    (Fall.S176.C006.current ++
    ([0x491450a029140420e01e85145426805ab02b050] ++
    (Fall.S176.C008.current ++
    ([0x495450a028140400e01e85145437820ab019508] ++
    ([0x495450a029140420e01e85145426801ab02b050] ++
    (Fall.S176.C011.current ++
    ([0x4954702128140400e01e851454268015f02b050] ++
    (Fall.S176.C013.current ++
    ([0x491451a029140420e01e851454378058100ab08] ++
    (Fall.S176.C015.current ++
    ([0x491c51a029140420e01e851454370058100ab08] ++
    (Fall.S176.C017.current ++
    ([0x4990102128148420e01e85155436825a8055500] ++
    Fall.S176.C019.current))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S176.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S176.C000.done
    (app Heavy.R360639.done
    (app Fall.S176.C002.done
    (app Heavy.R361346.done
    (app Fall.S176.C004.done
    (app Heavy.R361361.done
    (app Fall.S176.C006.done
    (app Heavy.R361407.done
    (app Fall.S176.C008.done
    (app Heavy.R361434.done
    (app Heavy.R361436.done
    (app Fall.S176.C011.done
    (app Heavy.R361470.done
    (app Fall.S176.C013.done
    (app Heavy.R361650.done
    (app Fall.S176.C015.done
    (app Heavy.R361725.done
    (app Fall.S176.C017.done
    (app Heavy.R362273.done
    Fall.S176.C019.done)))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S176
