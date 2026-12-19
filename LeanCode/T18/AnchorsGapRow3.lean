import T18.AnchorsGapBase
import T18.AnchorsGapTree3
import T18.AnchorsGapCheck3
import T18.AnchorsShared
import T18.AnchorsReflFreeData

namespace Thomson18.Anchors.Gap3
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

open Refl

theorem row : GapQ free3.cert free4.cert (55/49) (5/7) lo hi z :=
  gap_row free3.ratFits free4.ratFits free3.slices free4.slices
    free3.slices_flat free4.slices_flat
    (fun r s t => cached_sound r s t _ free3.asm)
    (fun r s t => cached_sound r s t _ free4.asm)
    p xs ys vx vy rx ry safe (55/49) (5/7) lo hi z eps sc
    (by norm_num [lo,hi]) (by norm_num [eps]) (by norm_num [sc]) (by norm_num) (by norm_num)
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) cx cy

#print axioms row
end Thomson18.Anchors.Gap3
