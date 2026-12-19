import T18.DeleteJoin
import T18.DeleteSeg.S078
import T18.DeleteFall.S078.C000
import T18.DeleteHeavy.S078.R159766
import T18.DeleteHeavy.S078.R159767
import T18.DeleteFall.S078.C003
import T18.DeleteHeavy.S078.R159772
import T18.DeleteFall.S078.C005
import T18.DeleteHeavy.S078.R159786
import T18.DeleteFall.S078.C007
import T18.DeleteHeavy.S078.R159789
import T18.DeleteHeavy.S078.R159795
import T18.DeleteFall.S078.C010
import T18.DeleteHeavy.S078.R160810
import T18.DeleteFall.S078.C012
import T18.DeleteHeavy.S078.R161189
import T18.DeleteFall.S078.C014
import T18.DeleteHeavy.S078.R161194
import T18.DeleteFall.S078.C016
import T18.DeleteHeavy.S078.R161212
import T18.DeleteFall.S078.C018
import T18.DeleteHeavy.S078.R161236
import T18.DeleteFall.S078.C020
import T18.DeleteHeavy.S078.R161626
import T18.DeleteFall.S078.C022
import T18.DeleteHeavy.S078.R161628
import T18.DeleteFall.S078.C024
import T18.DeleteHeavy.S078.R161637
import T18.DeleteFall.S078.C026
import T18.DeleteHeavy.S078.R161682
import T18.DeleteFall.S078.C028
import T18.DeleteHeavy.S078.R161755
import T18.DeleteFall.S078.C030
import T18.DeleteHeavy.S078.R161765
import T18.DeleteFall.S078.C032

/-! The deferred roots of forest segment 78 are solved: 33 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S078
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S078.todo =
    (Fall.S078.C000.current ++
    ([0x615c11a022140540a00d701d540da002d100b88] ++
    ([0x615c11a022140540a00d701d540da002c100f88] ++
    (Fall.S078.C003.current ++
    ([0x615c11a022140540a00d701d540d8003c100f88] ++
    (Fall.S078.C005.current ++
    ([0x615c21a022140540a00d701d14017c13411a820] ++
    (Fall.S078.C007.current ++
    ([0x615c31a022140540a00d701d540160134100f90] ++
    ([0x615c31a022140540a00d701d5401e0130100f90] ++
    (Fall.S078.C010.current ++
    ([0x415431a022150540a00d700554368113c000f88] ++
    (Fall.S078.C012.current ++
    ([0x415c11a022150540a00d700dd40da002d100b88] ++
    (Fall.S078.C014.current ++
    ([0x415c11a022150540a00d700dd40d8003c100f88] ++
    (Fall.S078.C016.current ++
    ([0x415c31a022150540a00d700dd40160134100f90] ++
    (Fall.S078.C018.current ++
    ([0x415c31a022150540a00d700dd409c000f801c18] ++
    (Fall.S078.C020.current ++
    ([0x415411a023150540a00d7009e00d2823a202b90] ++
    (Fall.S078.C022.current ++
    ([0x415411a023150540a00d7009e00d6023a200f90] ++
    (Fall.S078.C024.current ++
    ([0x415411a023150540a00d7009f00d2821a202b90] ++
    (Fall.S078.C026.current ++
    ([0x415411a022150540a00d7009d00da025a202f90] ++
    (Fall.S078.C028.current ++
    ([0x415431a022150540a00d7009d0017c134125a20] ++
    (Fall.S078.C030.current ++
    ([0x4154312022150540a00d7009f0017c174121a20] ++
    Fall.S078.C032.current)))))))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S078.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S078.C000.done
    (app Heavy.R159766.done
    (app Heavy.R159767.done
    (app Fall.S078.C003.done
    (app Heavy.R159772.done
    (app Fall.S078.C005.done
    (app Heavy.R159786.done
    (app Fall.S078.C007.done
    (app Heavy.R159789.done
    (app Heavy.R159795.done
    (app Fall.S078.C010.done
    (app Heavy.R160810.done
    (app Fall.S078.C012.done
    (app Heavy.R161189.done
    (app Fall.S078.C014.done
    (app Heavy.R161194.done
    (app Fall.S078.C016.done
    (app Heavy.R161212.done
    (app Fall.S078.C018.done
    (app Heavy.R161236.done
    (app Fall.S078.C020.done
    (app Heavy.R161626.done
    (app Fall.S078.C022.done
    (app Heavy.R161628.done
    (app Fall.S078.C024.done
    (app Heavy.R161637.done
    (app Fall.S078.C026.done
    (app Heavy.R161682.done
    (app Fall.S078.C028.done
    (app Heavy.R161755.done
    (app Fall.S078.C030.done
    (app Heavy.R161765.done
    Fall.S078.C032.done))))))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S078
