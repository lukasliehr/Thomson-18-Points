import T18.StrongShape.B378

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5204 leaf positions. -/
theorem part135_ok : Verified part135 (above (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23) :=
  Verified.batch (n := 1307) (t := part135Word) (b := (above (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23)) (by decide +kernel)
theorem part12_ok : Verified part12 (above (below (below (below (below (below (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9) 33 8) 59 8) 115 23) 23 23) 80 7) :=
  Verified.batch (n := 1306) (t := part12Word) (b := (above (below (below (below (below (below (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9) 33 8) 59 8) 115 23) 23 23) 80 7)) (by decide +kernel)
theorem part157_ok : Verified part157 (above (below (above (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 9) 149 22) :=
  Verified.batch (n := 1298) (t := part157Word) (b := (above (below (above (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 9) 149 22)) (by decide +kernel)
theorem part449_ok : Verified part449 (above (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23) :=
  Verified.batch (n := 1293) (t := part449Word) (b := (above (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23)) (by decide +kernel)

end
end Thomson18.Strong
