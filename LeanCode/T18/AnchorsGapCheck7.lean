import T18.AnchorsGapData7
import T18.AnchorsKCoreF7
import T18.AnchorsKCoreF8
import T18.AnchorsKMon

/-! Verify the signs of the exact rational rounding errors. -/
namespace Thomson18.Anchors.Gap7
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

open Refl
noncomputable def lo : Rat := (6/25)
noncomputable def hi : Rat := (2857142857/10000000000)
noncomputable def z : Rat := (81110710565381/100000000000000)
noncomputable def eps : Rat := (1/1000000000)
noncomputable def sc : Rat := (1/1267650600228229401496703205376)

theorem cx : nonneg (sub (rowP free7.ratData.c free8.ratData.c free7.slices free8.slices
    lo hi z eps (add (smul (hi - lo) vT) (con lo))) (smul sc (ofMons xs))) = true := by
  decide +kernel
theorem cy : nonneg (sub (guardP (add (smul (hi - lo) vT) (con lo)))
    (smul sc (ofMons ys))) = true := by
  decide +kernel
end Thomson18.Anchors.Gap7
