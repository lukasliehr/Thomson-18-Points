import T18.StrongShape.B221

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3450 leaf positions. -/
theorem part272_ok : Verified part272 (below (above (below (below (below (below (above (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22) 151 23) 37 23) 112 23) :=
  Verified.batch (n := 3450) (t := part272Word) (b := (below (above (below (below (below (below (above (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22) 151 23) 37 23) 112 23)) (by decide +kernel)

end
end Thomson18.Strong
