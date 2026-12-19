import T18.DeleteJoin
import T18.DeleteSeg.S180
import T18.DeleteFall.S180.C000
import T18.DeleteHeavy.S180.R368775
import T18.DeleteFall.S180.C002
import T18.DeleteHeavy.S180.R368783
import T18.DeleteHeavy.S180.R368784
import T18.DeleteFall.S180.C005
import T18.DeleteHeavy.S180.R368787
import T18.DeleteFall.S180.C007
import T18.DeleteHeavy.S180.R368868
import T18.DeleteFall.S180.C009
import T18.DeleteHeavy.S180.R369208
import T18.DeleteFall.S180.C011
import T18.DeleteHeavy.S180.R370443
import T18.DeleteFall.S180.C013
import T18.DeleteHeavy.S180.R370499
import T18.DeleteHeavy.S180.R370505
import T18.DeleteFall.S180.C016
import T18.DeleteHeavy.S180.R370547
import T18.DeleteFall.S180.C018

/-! The deferred roots of forest segment 180 are solved: 19 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S180
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S180.todo =
    (Fall.S180.C000.current ++
    ([0x4910502328158400e01e850de0ad40543005508] ++
    (Fall.S180.C002.current ++
    ([0x4914502328158400e01e850de0ad40055014308] ++
    ([0x4914502328150400e01e850de0ad40055014b08] ++
    (Fall.S180.C005.current ++
    ([0x4914502308158420e01e850de0ac4015502a810] ++
    (Fall.S180.C007.current ++
    ([0x491450a229150420e01e8509a02c082b060ab10] ++
    (Fall.S180.C009.current ++
    ([0x4994502328150400e01e850da0ad40055014b08] ++
    (Fall.S180.C011.current ++
    ([0x699450a029140420e01e151454720258100ab08] ++
    (Fall.S180.C013.current ++
    ([0x491450a029140420e01e951454370258100ab08] ++
    ([0x491450a029140400e01e951454370258500ab08] ++
    (Fall.S180.C016.current ++
    ([0x491c50a029140420e01e951454370058100ab08] ++
    Fall.S180.C018.current)))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S180.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S180.C000.done
    (app Heavy.R368775.done
    (app Fall.S180.C002.done
    (app Heavy.R368783.done
    (app Heavy.R368784.done
    (app Fall.S180.C005.done
    (app Heavy.R368787.done
    (app Fall.S180.C007.done
    (app Heavy.R368868.done
    (app Fall.S180.C009.done
    (app Heavy.R369208.done
    (app Fall.S180.C011.done
    (app Heavy.R370443.done
    (app Fall.S180.C013.done
    (app Heavy.R370499.done
    (app Heavy.R370505.done
    (app Fall.S180.C016.done
    (app Heavy.R370547.done
    Fall.S180.C018.done))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S180
