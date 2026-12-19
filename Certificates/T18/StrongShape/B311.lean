import T18.StrongShape.B308

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5208 leaf positions. -/
theorem part864_ok : Verified part864 (below (below (below (below full 80 9) 122 22) 39 22) 144 22) :=
  Verified.batch (n := 2609) (t := part864Word) (b := (below (below (below (below full 80 9) 122 22) 39 22) 144 22)) (by decide +kernel)
theorem part97_ok : Verified part97 (above (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) :=
  Verified.batch (n := 2599) (t := part97Word) (b := (above (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23)) (by decide +kernel)

end
end Thomson18.Strong
