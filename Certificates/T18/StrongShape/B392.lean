import T18.StrongShape.B389

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5390 leaf positions. -/
theorem part567_ok : Verified part567 (below (below (below (above full 143 22) 118 12) 94 22) 82 22) :=
  Verified.batch (n := 1081) (t := part567Word) (b := (below (below (below (above full 143 22) 118 12) 94 22) 82 22)) (by decide +kernel)
theorem part885_ok : Verified part885 (above (below (below (below (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 123 22) 4 22) :=
  Verified.batch (n := 1079) (t := part885Word) (b := (above (below (below (below (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 123 22) 4 22)) (by decide +kernel)
theorem part652_ok : Verified part652 (above (below (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) :=
  Verified.batch (n := 1079) (t := part652Word) (b := (above (below (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9)) (by decide +kernel)
theorem part123_ok : Verified part123 (above (below (below (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23) 152 23) 3 22) :=
  Verified.batch (n := 1076) (t := part123Word) (b := (above (below (below (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23) 152 23) 3 22)) (by decide +kernel)
theorem part802_ok : Verified part802 (above (below (below (below (below (below (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9) 62 22) 20 22) 81 22) 39 23) 6 9) :=
  Verified.batch (n := 1075) (t := part802Word) (b := (above (below (below (below (below (below (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9) 62 22) 20 22) 81 22) 39 23) 6 9)) (by decide +kernel)

end
end Thomson18.Strong
