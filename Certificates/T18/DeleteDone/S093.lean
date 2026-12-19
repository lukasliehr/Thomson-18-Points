import T18.DeleteJoin
import T18.DeleteSeg.S093
import T18.DeleteFall.S093.C000
import T18.DeleteHeavy.S093.R190588
import T18.DeleteFall.S093.C002
import T18.DeleteHeavy.S093.R190607
import T18.DeleteFall.S093.C004
import T18.DeleteHeavy.S093.R190616
import T18.DeleteFall.S093.C006
import T18.DeleteHeavy.S093.R190798
import T18.DeleteFall.S093.C008
import T18.DeleteHeavy.S093.R190871
import T18.DeleteFall.S093.C010
import T18.DeleteHeavy.S093.R191010
import T18.DeleteFall.S093.C012
import T18.DeleteHeavy.S093.R191106
import T18.DeleteFall.S093.C014
import T18.DeleteHeavy.S093.R191635
import T18.DeleteFall.S093.C016
import T18.DeleteHeavy.S093.R191731
import T18.DeleteFall.S093.C018
import T18.DeleteHeavy.S093.R191900
import T18.DeleteFall.S093.C020
import T18.DeleteHeavy.S093.R192094
import T18.DeleteFall.S093.C022
import T18.DeleteHeavy.S093.R192325
import T18.DeleteFall.S093.C024

/-! The deferred roots of forest segment 93 are solved: 25 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S093
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S093.todo =
    (Fall.S093.C000.current ++
    ([0x495410a220140540a00e8289a80da02ad202f90] ++
    (Fall.S093.C002.current ++
    ([0x495410a220140540a00e8289e80da022d202f90] ++
    (Fall.S093.C004.current ++
    ([0x495410a220140540a00e8289e00da023d202f90] ++
    (Fall.S093.C006.current ++
    ([0x4954302220140540a00e8289a8017c17412ad20] ++
    (Fall.S093.C008.current ++
    ([0x495430a221140540a00e8289a0097c22d00b428] ++
    (Fall.S093.C010.current ++
    ([0x4954302220140540a00e8289a80b542ad205590] ++
    (Fall.S093.C012.current ++
    ([0x4954302320148540a40e8289a00aac22d00b428] ++
    (Fall.S093.C014.current ++
    ([0x491450a223140560a00e8280a8372158180aa88] ++
    (Fall.S093.C016.current ++
    ([0x491410a223140560a40e8280a827015aa822c30] ++
    (Fall.S093.C018.current ++
    ([0x491450a223140560a00e8284a8370158180aa88] ++
    (Fall.S093.C020.current ++
    ([0x495410a023140560a40e8284a832031aa84a850] ++
    (Fall.S093.C022.current ++
    ([0x491c10a023140560a00e8284a8374258180aa88] ++
    Fall.S093.C024.current)))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S093.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S093.C000.done
    (app Heavy.R190588.done
    (app Fall.S093.C002.done
    (app Heavy.R190607.done
    (app Fall.S093.C004.done
    (app Heavy.R190616.done
    (app Fall.S093.C006.done
    (app Heavy.R190798.done
    (app Fall.S093.C008.done
    (app Heavy.R190871.done
    (app Fall.S093.C010.done
    (app Heavy.R191010.done
    (app Fall.S093.C012.done
    (app Heavy.R191106.done
    (app Fall.S093.C014.done
    (app Heavy.R191635.done
    (app Fall.S093.C016.done
    (app Heavy.R191731.done
    (app Fall.S093.C018.done
    (app Heavy.R191900.done
    (app Fall.S093.C020.done
    (app Heavy.R192094.done
    (app Fall.S093.C022.done
    (app Heavy.R192325.done
    Fall.S093.C024.done))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S093
