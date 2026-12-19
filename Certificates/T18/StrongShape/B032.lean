import T18.StrongShape.B027

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4923 leaf positions. -/
theorem part606_ok : Verified part606 (above (below (below (below (below (below (below (below (below full 74 12) 132 10) 92 10) 10 8) 82 8) 48 15) 141 9) 29 23) 136 9) :=
  Verified.batch (n := 4923) (t := part606Word) (b := (above (below (below (below (below (below (below (below (below full 74 12) 132 10) 92 10) 10 8) 82 8) 48 15) 141 9) 29 23) 136 9)) (by decide +kernel)

end
end Thomson18.Strong
