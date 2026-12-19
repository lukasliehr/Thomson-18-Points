import T18.DeleteJoin
import T18.DeleteSeg.S158
import T18.DeleteFall.S158.C000
import T18.DeleteHeavy.S158.R323686
import T18.DeleteHeavy.S158.R323687
import T18.DeleteFall.S158.C003
import T18.DeleteHeavy.S158.R323694
import T18.DeleteFall.S158.C005
import T18.DeleteHeavy.S158.R323775
import T18.DeleteFall.S158.C007
import T18.DeleteHeavy.S158.R325155
import T18.DeleteFall.S158.C009

/-! The deferred roots of forest segment 158 are solved: 10 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S158
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S158.todo =
    (Fall.S158.C000.current ++
    ([0x491c112122108540a8aa00edc12d40152401548] ++
    ([0x491c112122108540a8aa00edc12d40156000748] ++
    (Fall.S158.C003.current ++
    ([0x491c11a122100540a8aa00edc12d40017411a08] ++
    (Fall.S158.C005.current ++
    ([0x495c312022100540a8aa00edc10bc001e100748] ++
    (Fall.S158.C007.current ++
    ([0x495451a021100400a8aa855007b7801ac000f28] ++
    Fall.S158.C009.current))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S158.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S158.C000.done
    (app Heavy.R323686.done
    (app Heavy.R323687.done
    (app Fall.S158.C003.done
    (app Heavy.R323694.done
    (app Fall.S158.C005.done
    (app Heavy.R323775.done
    (app Fall.S158.C007.done
    (app Heavy.R325155.done
    Fall.S158.C009.done)))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S158
