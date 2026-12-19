import T18.StrongShape.B381

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4890 leaf positions. -/
theorem part451_ok : Verified part451 (above (below (above (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 66 23) 143 22) :=
  Verified.batch (n := 1227) (t := part451Word) (b := (above (below (above (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 66 23) 143 22)) (by decide +kernel)
theorem part88_ok : Verified part88 (above (below (below (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 1 22) 147 23) :=
  Verified.batch (n := 1224) (t := part88Word) (b := (above (below (below (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 1 22) 147 23)) (by decide +kernel)
theorem part176_ok : Verified part176 (above (below (below (below (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23) 149 22) 147 23) 4 23) :=
  Verified.batch (n := 1223) (t := part176Word) (b := (above (below (below (below (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23) 149 22) 147 23) 4 23)) (by decide +kernel)
theorem part753_ok : Verified part753 (above (above (below (below (below (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23) 68 23) 137 23) 133 23) 1 23) :=
  Verified.batch (n := 1216) (t := part753Word) (b := (above (above (below (below (below (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23) 68 23) 137 23) 133 23) 1 23)) (by decide +kernel)

end
end Thomson18.Strong
