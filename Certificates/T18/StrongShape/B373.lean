import T18.StrongShape.B371

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4590 leaf positions. -/
theorem part144_ok : Verified part144 (above (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) :=
  Verified.batch (n := 1543) (t := part144Word) (b := (above (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23)) (by decide +kernel)
theorem part240_ok : Verified part240 (above full 108 9) :=
  Verified.batch (n := 1536) (t := part240Word) (b := (above full 108 9)) (by decide +kernel)
theorem part905_ok : Verified part905 (above (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22) :=
  Verified.batch (n := 1511) (t := part905Word) (b := (above (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22)) (by decide +kernel)

end
end Thomson18.Strong
