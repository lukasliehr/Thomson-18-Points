import T18.StrongShape.B325

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4590 leaf positions. -/
theorem part630_ok : Verified part630 (below (below (below (below (below (below full 10 9) 146 9) 118 8) 48 8) 133 8) 137 9) :=
  Verified.batch (n := 2296) (t := part630Word) (b := (below (below (below (below (below (below full 10 9) 146 9) 118 8) 48 8) 133 8) 137 9)) (by decide +kernel)
theorem part736_ok : Verified part736 (below (above (below (below (below (below (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22) 69 22) 129 8) 22 23) 103 23) 82 23) :=
  Verified.batch (n := 2294) (t := part736Word) (b := (below (above (below (below (below (below (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22) 69 22) 129 8) 22 23) 103 23) 82 23)) (by decide +kernel)

end
end Thomson18.Strong
