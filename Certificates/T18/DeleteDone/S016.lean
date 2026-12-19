import T18.DeleteJoin
import T18.DeleteSeg.S016
import T18.DeleteFall.S016.C000
import T18.DeleteHeavy.S016.R33778
import T18.DeleteHeavy.S016.R33783
import T18.DeleteFall.S016.C003
import T18.DeleteHeavy.S016.R33787
import T18.DeleteHeavy.S016.R33788
import T18.DeleteFall.S016.C006
import T18.DeleteHeavy.S016.R33790
import T18.DeleteFall.S016.C008
import T18.DeleteHeavy.S016.R33835
import T18.DeleteHeavy.S016.R33836
import T18.DeleteFall.S016.C011
import T18.DeleteHeavy.S016.R33923
import T18.DeleteFall.S016.C013
import T18.DeleteHeavy.S016.R33957
import T18.DeleteHeavy.S016.R33973
import T18.DeleteHeavy.S016.R33978
import T18.DeleteFall.S016.C017
import T18.DeleteHeavy.S016.R33982
import T18.DeleteHeavy.S016.R33983
import T18.DeleteFall.S016.C020
import T18.DeleteHeavy.S016.R33985
import T18.DeleteFall.S016.C022
import T18.DeleteHeavy.S016.R34167
import T18.DeleteHeavy.S016.R34177
import T18.DeleteHeavy.S016.R34178
import T18.DeleteFall.S016.C026
import T18.DeleteHeavy.S016.R34181
import T18.DeleteFall.S016.C028

/-! The deferred roots of forest segment 16 are solved: 29 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S016
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S016.todo =
    (Fall.S016.C000.current ++
    ([0x6998502020108500a40a4074aa51545aa055540] ++
    ([0x699c502020108500a40a4074aa51545aa015540] ++
    (Fall.S016.C003.current ++
    ([0x699c50a020108500a40a0074aa51545aa0115c0] ++
    ([0x699c50a020108500a00a0074aa51545aa0117c0] ++
    (Fall.S016.C006.current ++
    ([0x699c50a021108500a00a0074aa51545aa0107c0] ++
    (Fall.S016.C008.current ++
    ([0x699c50a021100520a00a4074aa5154580c0aa88] ++
    ([0x699c50a021100520a00a4074aa5154582c0aa08] ++
    (Fall.S016.C011.current ++
    ([0x69dc70a020100500a00a0074aa515413e0007c8] ++
    (Fall.S016.C013.current ++
    ([0x69dc70a120100500a00a0074aa515411e0007c8] ++
    ([0x6998102020108500a40a4074aa55545aa055540] ++
    ([0x699c102020108500a40a4074aa55545aa015540] ++
    (Fall.S016.C017.current ++
    ([0x699c10a020108500a40a0074aa55545aa0115c0] ++
    ([0x699c10a020108500a00a0074aa55545aa0117c0] ++
    (Fall.S016.C020.current ++
    ([0x699c10a021108500a00a0074aa55545aa0107c0] ++
    (Fall.S016.C022.current ++
    ([0x69dc30a021100500a00a0074aa555412e0007c8] ++
    ([0x69dc30a020100500a00a0074aa555413d000bc8] ++
    ([0x69dc30a020100500a00a0074aa555413c000fc8] ++
    (Fall.S016.C026.current ++
    ([0x69dc30a020100500a00a0074aa555413e0007c8] ++
    Fall.S016.C028.current)))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S016.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S016.C000.done
    (app Heavy.R33778.done
    (app Heavy.R33783.done
    (app Fall.S016.C003.done
    (app Heavy.R33787.done
    (app Heavy.R33788.done
    (app Fall.S016.C006.done
    (app Heavy.R33790.done
    (app Fall.S016.C008.done
    (app Heavy.R33835.done
    (app Heavy.R33836.done
    (app Fall.S016.C011.done
    (app Heavy.R33923.done
    (app Fall.S016.C013.done
    (app Heavy.R33957.done
    (app Heavy.R33973.done
    (app Heavy.R33978.done
    (app Fall.S016.C017.done
    (app Heavy.R33982.done
    (app Heavy.R33983.done
    (app Fall.S016.C020.done
    (app Heavy.R33985.done
    (app Fall.S016.C022.done
    (app Heavy.R34167.done
    (app Heavy.R34177.done
    (app Heavy.R34178.done
    (app Fall.S016.C026.done
    (app Heavy.R34181.done
    Fall.S016.C028.done))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S016
