import T18.StrongShape.B032

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4902 leaf positions. -/
theorem part493_ok : Verified part493 (below (below (above (below (above (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 105 23) 17 23) 45 8) 149 23) :=
  Verified.batch (n := 4902) (t := part493Word) (b := (below (below (above (below (above (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 105 23) 17 23) 45 8) 149 23)) (by decide +kernel)

end
end Thomson18.Strong
