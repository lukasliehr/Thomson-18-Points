import T18.AnchorsKCoreC1
import T18.AnchorsKMon
import T18.AnchorsBand1

namespace Thomson18.Anchors
open Refl
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable def scale1 : Rat := 1949148874165887746617577027472831905124957800247727011628262049918670382620730779092633600000000000000000000000000

theorem match1_check : isZero (add (sortMons Band1.terms)
    (smul (-scale1) (add (headP cap1.ratData.c (39/50) (150755672288881/100000000000000) vT)
      (horner vT cap1.slices)))) = true := by decide +kernel

end Thomson18.Anchors
