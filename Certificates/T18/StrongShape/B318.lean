import T18.StrongShape.B315

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4961 leaf positions. -/
theorem part98_ok : Verified part98 (above (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) :=
  Verified.batch (n := 2487) (t := part98Word) (b := (above (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22)) (by decide +kernel)
theorem part370_ok : Verified part370 (above (below (above (below (above (below (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22) 105 22) 0 22) 5 23) 68 22) 148 23) :=
  Verified.batch (n := 2474) (t := part370Word) (b := (above (below (above (below (above (below (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22) 105 22) 0 22) 5 23) 68 22) 148 23)) (by decide +kernel)

end
end Thomson18.Strong
