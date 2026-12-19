import T18.AnchorsKCoreC0
import T18.AnchorsKMon
import T18.AnchorsBand0

namespace Thomson18.Anchors
open Refl
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable def scale0 : Rat := 535973203479448407918613644988304651246239571620682596795029751644908303260928365812028477900800000000000000000000000000

theorem match0_check : isZero (add (sortMons Band0.terms)
    (smul (-scale0) (add (headP cap0.ratData.c (161/200) (160128153805087/100000000000000) vT)
      (horner vT cap0.slices)))) = true := by decide +kernel

end Thomson18.Anchors
