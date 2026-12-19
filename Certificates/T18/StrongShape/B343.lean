import T18.StrongShape.B341

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4212 leaf positions. -/
theorem part435_ok : Verified part435 (above (above (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) :=
  Verified.batch (n := 2110) (t := part435Word) (b := (above (above (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22)) (by decide +kernel)
theorem part216_ok : Verified part216 (above (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) :=
  Verified.batch (n := 2102) (t := part216Word) (b := (above (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8)) (by decide +kernel)

end
end Thomson18.Strong
