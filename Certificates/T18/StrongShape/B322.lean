import T18.StrongShape.B320

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4782 leaf positions. -/
theorem part421_ok : Verified part421 (below (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) :=
  Verified.batch (n := 2394) (t := part421Word) (b := (below (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23)) (by decide +kernel)
theorem part28_ok : Verified part28 (below (below (below (below (below (below (below full 17 12) 21 22) 19 22) 48 22) 33 10) 54 22) 150 23) :=
  Verified.batch (n := 2388) (t := part28Word) (b := (below (below (below (below (below (below (below full 17 12) 21 22) 19 22) 48 22) 33 10) 54 22) 150 23)) (by decide +kernel)

end
end Thomson18.Strong
