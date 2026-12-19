import T18.StrongShape.B097

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4469 leaf positions. -/
theorem part11_ok : Verified part11 (below (below (below (below (below (below (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9) 33 8) 59 8) 115 23) 23 23) 80 7) :=
  Verified.batch (n := 4469) (t := part11Word) (b := (below (below (below (below (below (below (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9) 33 8) 59 8) 115 23) 23 23) 80 7)) (by decide +kernel)

end
end Thomson18.Strong
