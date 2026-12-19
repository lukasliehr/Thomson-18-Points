import T18.StrongShape.B319

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4755 leaf positions. -/
theorem part423_ok : Verified part423 (above (below (below (below (below (below (above (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 59 9) 141 22) 150 22) 152 22) 117 22) 17 23) :=
  Verified.batch (n := 2381) (t := part423Word) (b := (above (below (below (below (below (below (above (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 59 9) 141 22) 150 22) 152 22) 117 22) 17 23)) (by decide +kernel)
theorem part136_ok : Verified part136 (above (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) :=
  Verified.batch (n := 2374) (t := part136Word) (b := (above (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23)) (by decide +kernel)

end
end Thomson18.Strong
