import T18.StrongShape.B186

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3730 leaf positions. -/
theorem part208_ok : Verified part208 (below (below (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 73 7) :=
  Verified.batch (n := 3730) (t := part208Word) (b := (below (below (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 73 7)) (by decide +kernel)

end
end Thomson18.Strong
