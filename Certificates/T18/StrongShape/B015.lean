import T18.StrongShape.B014

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5011 leaf positions. -/
theorem part93_ok : Verified part93 (below (below (above (below (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22) 48 23) 60 7) 9 9) :=
  Verified.batch (n := 5011) (t := part93Word) (b := (below (below (above (below (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22) 48 23) 60 7) 9 9)) (by decide +kernel)

end
end Thomson18.Strong
