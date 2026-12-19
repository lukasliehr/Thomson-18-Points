import T18.AnchorsKCoreC2
import T18.AnchorsKMon
import T18.AnchorsBand2

namespace Thomson18.Anchors
open Refl
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable def scale2 : Rat := 68607810532320155444795460269304029003742958222693946862672592544468906056216472924160000000000000000000000000

theorem match2_check : isZero (add (sortMons Band2.terms)
    (smul (-scale2) (add (headP cap2.ratData.c (19/25) (72168783648703/50000000000000) vT)
      (horner vT cap2.slices)))) = true := by decide +kernel

end Thomson18.Anchors
