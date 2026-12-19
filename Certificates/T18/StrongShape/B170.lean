import T18.StrongShape.B165

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3929 leaf positions. -/
theorem part213_ok : Verified part213 (above (above (above (below (above (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 97 21) 79 11) 40 11) 91 8) :=
  Verified.batch (n := 3929) (t := part213Word) (b := (above (above (above (below (above (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 97 21) 79 11) 40 11) 91 8)) (by decide +kernel)

end
end Thomson18.Strong
