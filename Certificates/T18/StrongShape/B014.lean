import T18.StrongShape.B010

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5018 leaf positions. -/
theorem part184_ok : Verified part184 (below (below (below (below (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22) 48 23) 152 23) 33 22) :=
  Verified.batch (n := 5018) (t := part184Word) (b := (below (below (below (below (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22) 48 23) 152 23) 33 22)) (by decide +kernel)

end
end Thomson18.Strong
