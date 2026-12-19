import T18.AnchorsGapData10
import T18.AnchorsKCoreF10
import T18.AnchorsKCoreF11
import T18.AnchorsKMon

/-! Verify the signs of the exact rational rounding errors. -/
namespace Thomson18.Anchors.Gap10
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

open Refl
noncomputable def lo : Rat := (3771428571/10000000000)
noncomputable def hi : Rat := (4228571429/10000000000)
noncomputable def z : Rat := (22399111220129/25000000000000)
noncomputable def eps : Rat := (1/1000000000)
noncomputable def sc : Rat := (1/1267650600228229401496703205376)

theorem cx : nonneg (sub (rowP free10.ratData.c free11.ratData.c free10.slices free11.slices
    lo hi z eps (add (smul (hi - lo) vT) (con lo))) (smul sc (ofMons xs))) = true := by
  decide +kernel
theorem cy : nonneg (sub (guardP (add (smul (hi - lo) vT) (con lo)))
    (smul sc (ofMons ys))) = true := by
  decide +kernel
end Thomson18.Anchors.Gap10
