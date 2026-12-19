import T18.StrongShape.B367

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4727 leaf positions. -/
theorem part94_ok : Verified part94 (above (below (above (below (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22) 48 23) 60 7) 9 9) :=
  Verified.batch (n := 1580) (t := part94Word) (b := (above (below (above (below (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22) 48 23) 60 7) 9 9)) (by decide +kernel)
theorem part664_ok : Verified part664 (below (below (below full 122 12) 39 22) 80 22) :=
  Verified.batch (n := 1574) (t := part664Word) (b := (below (below (below full 122 12) 39 22) 80 22)) (by decide +kernel)
theorem part517_ok : Verified part517 (above (above (below (above (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 146 23) 17 23) 105 23) :=
  Verified.batch (n := 1573) (t := part517Word) (b := (above (above (below (above (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 146 23) 17 23) 105 23)) (by decide +kernel)

end
end Thomson18.Strong
