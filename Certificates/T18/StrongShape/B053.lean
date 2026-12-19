import T18.StrongShape.B048

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4785 leaf positions. -/
theorem part436_ok : Verified part436 (below (below (below (below (below (below (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 143 23) 136 23) 152 22) 141 22) 150 22) :=
  Verified.batch (n := 4785) (t := part436Word) (b := (below (below (below (below (below (below (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 143 23) 136 23) 152 22) 141 22) 150 22)) (by decide +kernel)

end
end Thomson18.Strong
