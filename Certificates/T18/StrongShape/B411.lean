import T18.StrongShape.B408

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5175 leaf positions. -/
theorem part466_ok : Verified part466 (above (above (below (below (below (below (below full 103 10) 94 9) 135 23) 133 9) 9 8) 126 10) 60 8) :=
  Verified.batch (n := 590) (t := part466Word) (b := (above (above (below (below (below (below (below full 103 10) 94 9) 135 23) 133 9) 9 8) 126 10) 60 8)) (by decide +kernel)
theorem part309_ok : Verified part309 (above (below (above (below (below (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22) 138 22) 20 22) 136 23) 3 22) :=
  Verified.batch (n := 589) (t := part309Word) (b := (above (below (above (below (below (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22) 138 22) 20 22) 136 23) 3 22)) (by decide +kernel)
theorem part507_ok : Verified part507 (above (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8) :=
  Verified.batch (n := 583) (t := part507Word) (b := (above (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8)) (by decide +kernel)
theorem part834_ok : Verified part834 (above (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9) :=
  Verified.batch (n := 580) (t := part834Word) (b := (above (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9)) (by decide +kernel)
theorem part439_ok : Verified part439 (above (below (below (below (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 143 23) 136 23) 152 22) :=
  Verified.batch (n := 580) (t := part439Word) (b := (above (below (below (below (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 143 23) 136 23) 152 22)) (by decide +kernel)
theorem part901_ok : Verified part901 (above (below (below (below (below (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22) 4 22) 20 22) 151 22) 38 22) :=
  Verified.batch (n := 564) (t := part901Word) (b := (above (below (below (below (below (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22) 4 22) 20 22) 151 22) 38 22)) (by decide +kernel)
theorem part92_ok : Verified part92 (above (below (below (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22) 48 23) 33 22) :=
  Verified.batch (n := 563) (t := part92Word) (b := (above (below (below (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22) 48 23) 33 22)) (by decide +kernel)
theorem part8_ok : Verified part8 (above (above (above (below (below full 75 22) 87 11) 117 22) 122 22) 115 9) :=
  Verified.batch (n := 563) (t := part8Word) (b := (above (above (above (below (below full 75 22) 87 11) 117 22) 122 22) 115 9)) (by decide +kernel)
theorem part803_ok : Verified part803 (above (below (below (below (below (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9) 62 22) 20 22) 81 22) 39 23) :=
  Verified.batch (n := 563) (t := part803Word) (b := (above (below (below (below (below (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9) 62 22) 20 22) 81 22) 39 23)) (by decide +kernel)

end
end Thomson18.Strong
