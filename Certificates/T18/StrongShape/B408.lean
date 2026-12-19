import T18.StrongShape.B405

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5310 leaf positions. -/
theorem part438_ok : Verified part438 (above (below (below (below (below (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 143 23) 136 23) 152 22) 141 22) :=
  Verified.batch (n := 676) (t := part438Word) (b := (above (below (below (below (below (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 143 23) 136 23) 152 22) 141 22)) (by decide +kernel)
theorem part774_ok : Verified part774 (above (below (below (below (below (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22) 20 22) 113 22) 81 22) 122 8) :=
  Verified.batch (n := 670) (t := part774Word) (b := (above (below (below (below (below (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22) 20 22) 113 22) 81 22) 122 8)) (by decide +kernel)
theorem part317_ok : Verified part317 (above (below (above (above (above (below (below full 123 17) 123 9) 62 22) 20 22) 67 22) 129 9) 0 22) :=
  Verified.batch (n := 670) (t := part317Word) (b := (above (below (above (above (above (below (below full 123 17) 123 9) 62 22) 20 22) 67 22) 129 9) 0 22)) (by decide +kernel)
theorem part773_ok : Verified part773 (above (below (below (below (below (below (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22) 20 22) 113 22) 81 22) 122 8) 6 9) :=
  Verified.batch (n := 664) (t := part773Word) (b := (above (below (below (below (below (below (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22) 20 22) 113 22) 81 22) 122 8) 6 9)) (by decide +kernel)
theorem part575_ok : Verified part575 (above (below (below full 149 9) 9 9) 144 8) :=
  Verified.batch (n := 663) (t := part575Word) (b := (above (below (below full 149 9) 9 9) 144 8)) (by decide +kernel)
theorem part207_ok : Verified part207 (below (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) :=
  Verified.batch (n := 659) (t := part207Word) (b := (below (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9)) (by decide +kernel)
theorem part134_ok : Verified part134 (above (below (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23) 137 22) :=
  Verified.batch (n := 654) (t := part134Word) (b := (above (below (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23) 137 22)) (by decide +kernel)
theorem part224_ok : Verified part224 (above (below (above (below (below (below (below (below full 108 9) 131 9) 20 22) 75 22) 117 22) 22 22) 150 23) 62 22) :=
  Verified.batch (n := 654) (t := part224Word) (b := (above (below (above (below (below (below (below (below full 108 9) 131 9) 20 22) 75 22) 117 22) 22 22) 150 23) 62 22)) (by decide +kernel)

end
end Thomson18.Strong
