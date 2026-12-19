import T18.StrongShape.B046

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4806 leaf positions. -/
theorem part187_ok : Verified part187 (below (below (above (below (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22) 48 23) 60 8) 152 23) :=
  Verified.batch (n := 4806) (t := part187Word) (b := (below (below (above (below (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22) 48 23) 60 8) 152 23)) (by decide +kernel)

end
end Thomson18.Strong
