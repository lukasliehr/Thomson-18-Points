import T18.StrongShape.B058

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4750 leaf positions. -/
theorem part676_ok : Verified part676 (above (below (below (below (below (below (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24) 9 23) 97 24) 121 22) 144 24) 114 8) :=
  Verified.batch (n := 4750) (t := part676Word) (b := (above (below (below (below (below (below (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24) 9 23) 97 24) 121 22) 144 24) 114 8)) (by decide +kernel)

end
end Thomson18.Strong
