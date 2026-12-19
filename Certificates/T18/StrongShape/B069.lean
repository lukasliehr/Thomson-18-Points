import T18.StrongShape.B067

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4689 leaf positions. -/
theorem part473_ok : Verified part473 (above (below (below (below (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 54 22) 75 22) 17 22) :=
  Verified.batch (n := 4689) (t := part473Word) (b := (above (below (below (below (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 54 22) 75 22) 17 22)) (by decide +kernel)

end
end Thomson18.Strong
