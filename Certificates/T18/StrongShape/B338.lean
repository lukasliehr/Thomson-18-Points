import T18.StrongShape.B334

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4328 leaf positions. -/
theorem part124_ok : Verified part124 (above (below (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23) 152 23) :=
  Verified.batch (n := 2165) (t := part124Word) (b := (above (below (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23) 152 23)) (by decide +kernel)
theorem part404_ok : Verified part404 (above (below (below (above (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 98 22) 0 22) 22 22) :=
  Verified.batch (n := 2163) (t := part404Word) (b := (above (below (below (above (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 98 22) 0 22) 22 22)) (by decide +kernel)

end
end Thomson18.Strong
