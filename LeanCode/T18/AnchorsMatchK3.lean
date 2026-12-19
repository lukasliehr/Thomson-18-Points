import T18.AnchorsKCoreC3
import T18.AnchorsKCoreC4
import T18.AnchorsKMon
import T18.AnchorsBand3

namespace Thomson18.Anchors
open Refl
set_option maxRecDepth 100000
set_option Elab.async false

theorem match3_check : nonneg (sub
    (add (rowP cap3.ratData.c cap4.ratData.c cap3.slices cap4.slices
      (93/125) (19/25) (17469281074217/12500000000000) 0 vT) extraP)
    (smul (1/1208925819614629174706176) (sortMons Band3.terms))) = true := by
  decide +kernel

end Thomson18.Anchors
