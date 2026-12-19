import T18.StrongShape.B051

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4784 leaf positions. -/
theorem part241_ok : Verified part241 (below (below (below (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22) 37 23) 151 23) :=
  Verified.batch (n := 4784) (t := part241Word) (b := (below (below (below (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22) 37 23) 151 23)) (by decide +kernel)

end
end Thomson18.Strong
