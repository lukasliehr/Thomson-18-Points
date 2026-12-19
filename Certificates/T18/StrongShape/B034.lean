import T18.StrongShape.B030

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4898 leaf positions. -/
theorem part249_ok : Verified part249 (below (below (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 33 23) :=
  Verified.batch (n := 4898) (t := part249Word) (b := (below (below (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 33 23)) (by decide +kernel)

end
end Thomson18.Strong
