import T18.StrongShape.B347

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3986 leaf positions. -/
theorem part579_ok : Verified part579 (above (below (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) :=
  Verified.batch (n := 2000) (t := part579Word) (b := (above (below (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22)) (by decide +kernel)
theorem part750_ok : Verified part750 (above (below (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 1 23) :=
  Verified.batch (n := 1986) (t := part750Word) (b := (above (below (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 1 23)) (by decide +kernel)

end
end Thomson18.Strong
