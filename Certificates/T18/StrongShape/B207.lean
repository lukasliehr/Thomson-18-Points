import T18.StrongShape.B204

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3552 leaf positions. -/
theorem part269_ok : Verified part269 (above (below (above (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 151 23) 4 23) :=
  Verified.batch (n := 3552) (t := part269Word) (b := (above (below (above (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 151 23) 4 23)) (by decide +kernel)

end
end Thomson18.Strong
