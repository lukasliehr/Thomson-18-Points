import T18.StrongShape.B169

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3902 leaf positions. -/
theorem part349_ok : Verified part349 (above (below (above (below (below (below (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22) 23 23) 145 23) 55 8) 136 22) 49 8) :=
  Verified.batch (n := 3902) (t := part349Word) (b := (above (below (above (below (below (below (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22) 23 23) 145 23) 55 8) 136 22) 49 8)) (by decide +kernel)

end
end Thomson18.Strong
