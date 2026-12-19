import T18.StrongShape.B340

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4153 leaf positions. -/
theorem part256_ok : Verified part256 (above (above (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 143 23) :=
  Verified.batch (n := 2093) (t := part256Word) (b := (above (above (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 143 23)) (by decide +kernel)
theorem part39_ok : Verified part39 (above (above (below (below full 17 12) 21 22) 19 22) 48 22) :=
  Verified.batch (n := 2060) (t := part39Word) (b := (above (above (below (below full 17 12) 21 22) 19 22) 48 22)) (by decide +kernel)

end
end Thomson18.Strong
