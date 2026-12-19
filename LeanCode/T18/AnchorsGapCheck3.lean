import T18.AnchorsGapData3
import T18.AnchorsKCoreF3
import T18.AnchorsKCoreF4
import T18.AnchorsKMon

/-! Verify the signs of the exact rational rounding errors. -/
namespace Thomson18.Anchors.Gap3
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

open Refl
noncomputable def lo : Rat := (571428571/10000000000)
noncomputable def hi : Rat := (1028571429/10000000000)
noncomputable def z : Rat := (36410954061893/50000000000000)
noncomputable def eps : Rat := (1/1000000000)
noncomputable def sc : Rat := (1/1267650600228229401496703205376)

theorem cx : nonneg (sub (rowP free3.ratData.c free4.ratData.c free3.slices free4.slices
    lo hi z eps (add (smul (hi - lo) vT) (con lo))) (smul sc (ofMons xs))) = true := by
  decide +kernel
theorem cy : nonneg (sub (guardP (add (smul (hi - lo) vT) (con lo)))
    (smul sc (ofMons ys))) = true := by
  decide +kernel
end Thomson18.Anchors.Gap3
