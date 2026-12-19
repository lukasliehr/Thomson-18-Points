import T18.StrongShape.B390

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5315 leaf positions. -/
theorem part457_ok : Verified part457 (above (below (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22) :=
  Verified.batch (n := 1074) (t := part457Word) (b := (above (below (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22)) (by decide +kernel)
theorem part130_ok : Verified part130 (above (below (below (below (below (below (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23) 137 22) 147 23) 149 22) 1 22) 105 9) :=
  Verified.batch (n := 1073) (t := part130Word) (b := (above (below (below (below (below (below (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23) 137 22) 147 23) 149 22) 1 22) 105 9)) (by decide +kernel)
theorem part691_ok : Verified part691 (below (below (below (below (below (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8) 104 8) 97 21) 73 21) 102 9) :=
  Verified.batch (n := 1065) (t := part691Word) (b := (below (below (below (below (below (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8) 104 8) 97 21) 73 21) 102 9)) (by decide +kernel)
theorem part186_ok : Verified part186 (above (below (below (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22) 48 23) 152 23) :=
  Verified.batch (n := 1053) (t := part186Word) (b := (above (below (below (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22) 48 23) 152 23)) (by decide +kernel)
theorem part114_ok : Verified part114 (above (below (below (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22) 152 23) 17 23) :=
  Verified.batch (n := 1050) (t := part114Word) (b := (above (below (below (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22) 152 23) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
