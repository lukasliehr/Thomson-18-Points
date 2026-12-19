import T18.StrongShape.B353

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3846 leaf positions. -/
theorem part770_ok : Verified part770 (below (below (below (below (below (below (below (below (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22) 20 22) 113 22) 81 22) 122 8) 6 9) 131 23) 117 23) :=
  Verified.batch (n := 1923) (t := part770Word) (b := (below (below (below (below (below (below (below (below (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22) 20 22) 113 22) 81 22) 122 8) 6 9) 131 23) 117 23)) (by decide +kernel)
theorem part623_ok : Verified part623 (above (below (below (below (below (below (below full 17 10) 133 9) 103 8) 60 23) 49 23) 37 23) 45 8) :=
  Verified.batch (n := 1923) (t := part623Word) (b := (above (below (below (below (below (below (below full 17 10) 133 9) 103 8) 60 23) 49 23) 37 23) 45 8)) (by decide +kernel)

end
end Thomson18.Strong
