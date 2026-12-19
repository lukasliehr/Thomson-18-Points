import T18.StrongShape.B016

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4994 leaf positions. -/
theorem part258_ok : Verified part258 (below (above (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 138 22) :=
  Verified.batch (n := 4994) (t := part258Word) (b := (below (above (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 138 22)) (by decide +kernel)

end
end Thomson18.Strong
