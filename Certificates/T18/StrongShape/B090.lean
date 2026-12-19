import T18.StrongShape.B089

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4540 leaf positions. -/
theorem part243_ok : Verified part243 (below (below (below (below (above (below (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22) 37 23) 4 23) 143 23) 151 23) 146 22) :=
  Verified.batch (n := 4540) (t := part243Word) (b := (below (below (below (below (above (below (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22) 37 23) 4 23) 143 23) 151 23) 146 22)) (by decide +kernel)

end
end Thomson18.Strong
