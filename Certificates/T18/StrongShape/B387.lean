import T18.StrongShape.B384

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4747 leaf positions. -/
theorem part868_ok : Verified part868 (below (below (below (below (below (below (below (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 69 8) 4 23) 1 22) 151 23) 38 22) 144 22) :=
  Verified.batch (n := 1190) (t := part868Word) (b := (below (below (below (below (below (below (below (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 69 8) 4 23) 1 22) 151 23) 38 22) 144 22)) (by decide +kernel)
theorem part133_ok : Verified part133 (above (below (below (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23) 137 22) 147 23) :=
  Verified.batch (n := 1188) (t := part133Word) (b := (above (below (below (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23) 137 22) 147 23)) (by decide +kernel)
theorem part902_ok : Verified part902 (above (below (below (below (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22) 4 22) 20 22) 151 22) :=
  Verified.batch (n := 1186) (t := part902Word) (b := (above (below (below (below (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22) 4 22) 20 22) 151 22)) (by decide +kernel)
theorem part878_ok : Verified part878 (above (below (below (above (above (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 144 23) 69 8) 4 22) 151 23) :=
  Verified.batch (n := 1183) (t := part878Word) (b := (above (below (below (above (above (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 144 23) 69 8) 4 22) 151 23)) (by decide +kernel)

end
end Thomson18.Strong
