import T18.StrongShape.B383

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4784 leaf positions. -/
theorem part418_ok : Verified part418 (above (below (below (above (below (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 117 22) 152 22) 141 22) :=
  Verified.batch (n := 1198) (t := part418Word) (b := (above (below (below (above (below (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 117 22) 152 22) 141 22)) (by decide +kernel)
theorem part364_ok : Verified part364 (above (below (below (below (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 143 22) 22 22) :=
  Verified.batch (n := 1197) (t := part364Word) (b := (above (below (below (below (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 143 22) 22 22)) (by decide +kernel)
theorem part581_ok : Verified part581 (above (below (below (below (below (below (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 75 22) 38 22) 117 23) 144 23) 94 23) :=
  Verified.batch (n := 1197) (t := part581Word) (b := (above (below (below (below (below (below (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 75 22) 38 22) 117 23) 144 23) 94 23)) (by decide +kernel)
theorem part924_ok : Verified part924 (above full 126 9) :=
  Verified.batch (n := 1192) (t := part924Word) (b := (above full 126 9)) (by decide +kernel)

end
end Thomson18.Strong
