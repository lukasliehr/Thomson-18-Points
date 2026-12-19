import T18.StrongShape.B172

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3891 leaf positions. -/
theorem part122_ok : Verified part122 (above (below (below (below (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23) 152 23) 3 22) 105 9) :=
  Verified.batch (n := 3891) (t := part122Word) (b := (above (below (below (below (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23) 152 23) 3 22) 105 9)) (by decide +kernel)

end
end Thomson18.Strong
