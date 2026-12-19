import T18.StrongShape.B374

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4363 leaf positions. -/
theorem part106_ok : Verified part106 (above (below (below (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23) 1 22) 17 23) :=
  Verified.batch (n := 1457) (t := part106Word) (b := (above (below (below (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23) 1 22) 17 23)) (by decide +kernel)
theorem part441_ok : Verified part441 (above (below (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 143 23) :=
  Verified.batch (n := 1454) (t := part441Word) (b := (above (below (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 143 23)) (by decide +kernel)
theorem part871_ok : Verified part871 (above (below (below (below (below (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 69 8) 4 23) 1 22) 151 23) :=
  Verified.batch (n := 1452) (t := part871Word) (b := (above (below (below (below (below (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 69 8) 4 23) 1 22) 151 23)) (by decide +kernel)

end
end Thomson18.Strong
