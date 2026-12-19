import T18.StrongShape.B322

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4665 leaf positions. -/
theorem part80_ok : Verified part80 (below (above (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 81 23) :=
  Verified.batch (n := 2336) (t := part80Word) (b := (below (above (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 81 23)) (by decide +kernel)
theorem part563_ok : Verified part563 (above (below (below (below (below full 143 22) 118 11) 92 9) 94 23) 147 23) :=
  Verified.batch (n := 2329) (t := part563Word) (b := (above (below (below (below (below full 143 22) 118 11) 92 9) 94 23) 147 23)) (by decide +kernel)

end
end Thomson18.Strong
