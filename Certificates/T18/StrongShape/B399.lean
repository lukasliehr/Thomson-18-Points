import T18.StrongShape.B396

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5503 leaf positions. -/
theorem part708_ok : Verified part708 (above (below (below (below (below full 117 13) 48 12) 9 10) 142 10) 92 9) :=
  Verified.batch (n := 932) (t := part708Word) (b := (above (below (below (below (below full 117 13) 48 12) 9 10) 142 10) 92 9)) (by decide +kernel)
theorem part705_ok : Verified part705 (above (below (below (below (below (below (below (below full 117 13) 48 12) 9 10) 142 10) 92 9) 133 8) 6 23) 60 7) :=
  Verified.batch (n := 927) (t := part705Word) (b := (above (below (below (below (below (below (below (below full 117 13) 48 12) 9 10) 142 10) 92 9) 133 8) 6 23) 60 7)) (by decide +kernel)
theorem part389_ok : Verified part389 (above (below (above (below (below (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23) 69 22) 82 23) 68 22) 138 22) :=
  Verified.batch (n := 915) (t := part389Word) (b := (above (below (above (below (below (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23) 69 22) 82 23) 68 22) 138 22)) (by decide +kernel)
theorem part162_ok : Verified part162 (above (below (below (below (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 23) 152 23) 82 8) :=
  Verified.batch (n := 912) (t := part162Word) (b := (above (below (below (below (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 23) 152 23) 82 8)) (by decide +kernel)
theorem part132_ok : Verified part132 (above (below (below (below (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23) 137 22) 147 23) 149 22) :=
  Verified.batch (n := 910) (t := part132Word) (b := (above (below (below (below (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23) 137 22) 147 23) 149 22)) (by decide +kernel)
theorem part791_ok : Verified part791 (below (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23) :=
  Verified.batch (n := 907) (t := part791Word) (b := (below (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
