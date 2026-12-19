import T18.StrongShape.B116

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4318 leaf positions. -/
theorem part779_ok : Verified part779 (below (below (below (below (below (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22) 93 23) 6 8) 81 22) 1 22) 151 23) :=
  Verified.batch (n := 4318) (t := part779Word) (b := (below (below (below (below (below (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22) 93 23) 6 8) 81 22) 1 22) 151 23)) (by decide +kernel)

end
end Thomson18.Strong
