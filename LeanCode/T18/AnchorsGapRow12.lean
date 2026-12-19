import T18.AnchorsGapBase
import T18.AnchorsGapTree12
import T18.AnchorsGapCheck12
import T18.AnchorsShared
import T18.AnchorsReflFreeData

namespace Thomson18.Anchors.Gap12
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

open Refl

theorem row : GapQ free12.cert free13.cert (55/49) (5/7) lo hi z :=
  gap_row free12.ratFits free13.ratFits free12.slices free13.slices
    free12.slices_flat free13.slices_flat
    (fun r s t => cached_sound r s t _ free12.asm)
    (fun r s t => cached_sound r s t _ free13.asm)
    p xs ys vx vy rx ry safe (55/49) (5/7) lo hi z eps sc
    (by norm_num [lo,hi]) (by norm_num [eps]) (by norm_num [sc]) (by norm_num) (by norm_num)
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) cx cy

#print axioms row
end Thomson18.Anchors.Gap12
