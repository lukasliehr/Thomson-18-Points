import T18.StrongShape.B217

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3464 leaf positions. -/
theorem part440_ok : Verified part440 (above (below (below (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 143 23) 136 23) :=
  Verified.batch (n := 3464) (t := part440Word) (b := (above (below (below (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 143 23) 136 23)) (by decide +kernel)

end
end Thomson18.Strong
