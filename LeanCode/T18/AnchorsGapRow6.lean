import T18.AnchorsGapBase
import T18.AnchorsGapTree6
import T18.AnchorsGapCheck6
import T18.AnchorsShared
import T18.AnchorsReflFreeData

namespace Thomson18.Anchors.Gap6
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

open Refl

theorem row : GapQ free6.cert free7.cert (55/49) (5/7) lo hi z :=
  gap_row free6.ratFits free7.ratFits free6.slices free7.slices
    free6.slices_flat free7.slices_flat
    (fun r s t => cached_sound r s t _ free6.asm)
    (fun r s t => cached_sound r s t _ free7.asm)
    p xs ys vx vy rx ry safe (55/49) (5/7) lo hi z eps sc
    (by norm_num [lo,hi]) (by norm_num [eps]) (by norm_num [sc]) (by norm_num) (by norm_num)
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) cx cy

#print axioms row
end Thomson18.Anchors.Gap6
