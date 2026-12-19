import T18.StrongShape.B387

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5630 leaf positions. -/
theorem part872_ok : Verified part872 (above (below (below (below (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 69 8) 4 23) 1 22) :=
  Verified.batch (n := 1143) (t := part872Word) (b := (above (below (below (below (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 69 8) 4 23) 1 22)) (by decide +kernel)
theorem part659_ok : Verified part659 (above (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) :=
  Verified.batch (n := 1137) (t := part659Word) (b := (above (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9)) (by decide +kernel)
theorem part231_ok : Verified part231 (above (below (below (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 146 22) :=
  Verified.batch (n := 1123) (t := part231Word) (b := (above (below (below (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 146 22)) (by decide +kernel)
theorem part838_ok : Verified part838 (above (below (below (below (below (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9) 4 22) 20 22) 62 22) 113 22) :=
  Verified.batch (n := 1116) (t := part838Word) (b := (above (below (below (below (below (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9) 4 22) 20 22) 62 22) 113 22)) (by decide +kernel)
theorem part141_ok : Verified part141 (above (below (below (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23) 1 22) 17 23) :=
  Verified.batch (n := 1111) (t := part141Word) (b := (above (below (below (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23) 1 22) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
