import T18.AnchorsGapBase
import T18.AnchorsGapTree11
import T18.AnchorsGapCheck11
import T18.AnchorsShared
import T18.AnchorsReflFreeData

namespace Thomson18.Anchors.Gap11
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

open Refl

theorem row : GapQ free11.cert free12.cert (55/49) (5/7) lo hi z :=
  gap_row free11.ratFits free12.ratFits free11.slices free12.slices
    free11.slices_flat free12.slices_flat
    (fun r s t => cached_sound r s t _ free11.asm)
    (fun r s t => cached_sound r s t _ free12.asm)
    p xs ys vx vy rx ry safe (55/49) (5/7) lo hi z eps sc
    (by norm_num [lo,hi]) (by norm_num [eps]) (by norm_num [sc]) (by norm_num) (by norm_num)
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) cx cy

#print axioms row
end Thomson18.Anchors.Gap11
