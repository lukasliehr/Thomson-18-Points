import T18.StrongShape.B185

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3765 leaf positions. -/
theorem part126_ok : Verified part126 (above (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) :=
  Verified.batch (n := 3765) (t := part126Word) (b := (above (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22)) (by decide +kernel)

end
end Thomson18.Strong
