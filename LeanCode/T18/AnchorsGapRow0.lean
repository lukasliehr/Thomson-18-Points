import T18.AnchorsGapBase
import T18.AnchorsGapTree0
import T18.AnchorsGapCheck0
import T18.AnchorsShared
import T18.AnchorsReflFreeData

namespace Thomson18.Anchors.Gap0
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

open Refl

theorem row : GapQ free0.cert free1.cert (55/49) (5/7) lo hi z :=
  gap_row free0.ratFits free1.ratFits free0.slices free1.slices
    free0.slices_flat free1.slices_flat
    (fun r s t => cached_sound r s t _ free0.asm)
    (fun r s t => cached_sound r s t _ free1.asm)
    p xs ys vx vy rx ry safe (55/49) (5/7) lo hi z eps sc
    (by norm_num [lo,hi]) (by norm_num [eps]) (by norm_num [sc]) (by norm_num) (by norm_num)
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) cx cy

#print axioms row
end Thomson18.Anchors.Gap0
