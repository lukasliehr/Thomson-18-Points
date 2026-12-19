import T18.StrongShape.B399

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5028 leaf positions. -/
theorem part700_ok : Verified part700 (above (below full 117 14) 23 8) :=
  Verified.batch (n := 844) (t := part700Word) (b := (above (below full 117 14) 23 8)) (by decide +kernel)
theorem part833_ok : Verified part833 (above (below (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9) 62 22) :=
  Verified.batch (n := 844) (t := part833Word) (b := (above (below (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9) 62 22)) (by decide +kernel)
theorem part783_ok : Verified part783 (above (below (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22) 93 23) 6 8) :=
  Verified.batch (n := 838) (t := part783Word) (b := (above (below (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22) 93 23) 6 8)) (by decide +kernel)
theorem part594_ok : Verified part594 (above (above (above (below (below full 122 10) 69 10) 39 22) 136 22) 80 8) :=
  Verified.batch (n := 837) (t := part594Word) (b := (above (above (above (below (below full 122 10) 69 10) 39 22) 136 22) 80 8)) (by decide +kernel)
theorem part749_ok : Verified part749 (above (above (below (below (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 1 23) 133 23) 142 8) :=
  Verified.batch (n := 835) (t := part749Word) (b := (above (above (below (below (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 1 23) 133 23) 142 8)) (by decide +kernel)
theorem part225_ok : Verified part225 (above (above (below (below (below (below (below full 108 9) 131 9) 20 22) 75 22) 117 22) 22 22) 150 23) :=
  Verified.batch (n := 830) (t := part225Word) (b := (above (above (below (below (below (below (below full 108 9) 131 9) 20 22) 75 22) 117 22) 22 22) 150 23)) (by decide +kernel)

end
end Thomson18.Strong
