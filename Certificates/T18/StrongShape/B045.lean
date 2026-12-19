import T18.StrongShape.B044

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4828 leaf positions. -/
theorem part101_ok : Verified part101 (below (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23) 1 22) 17 23) 82 8) 4 22) 147 23) 143 22) :=
  Verified.batch (n := 4828) (t := part101Word) (b := (below (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23) 1 22) 17 23) 82 8) 4 22) 147 23) 143 22)) (by decide +kernel)

end
end Thomson18.Strong
