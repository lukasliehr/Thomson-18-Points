import T18.AnchorsGapData12
import T18.AnchorsKCoreF12
import T18.AnchorsKCoreF13
import T18.AnchorsKMon

/-! Verify the signs of the exact rational rounding errors. -/
namespace Thomson18.Anchors.Gap12
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

open Refl
noncomputable def lo : Rat := (2342857143/5000000000)
noncomputable def hi : Rat := (5142857143/10000000000)
noncomputable def z : Rat := (96997949210503/100000000000000)
noncomputable def eps : Rat := (1/1000000000)
noncomputable def sc : Rat := (1/1267650600228229401496703205376)

theorem cx : nonneg (sub (rowP free12.ratData.c free13.ratData.c free12.slices free13.slices
    lo hi z eps (add (smul (hi - lo) vT) (con lo))) (smul sc (ofMons xs))) = true := by
  decide +kernel
theorem cy : nonneg (sub (guardP (add (smul (hi - lo) vT) (con lo)))
    (smul sc (ofMons ys))) = true := by
  decide +kernel
end Thomson18.Anchors.Gap12
