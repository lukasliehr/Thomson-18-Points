import T18.StrongShape.B364

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4827 leaf positions. -/
theorem part235_ok : Verified part235 (above (below (below (above (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 87 23) 45 8) :=
  Verified.batch (n := 1611) (t := part235Word) (b := (above (below (below (above (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 87 23) 45 8)) (by decide +kernel)
theorem part236_ok : Verified part236 (above (below (above (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 87 23) :=
  Verified.batch (n := 1610) (t := part236Word) (b := (above (below (above (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 87 23)) (by decide +kernel)
theorem part281_ok : Verified part281 (above (below (below full 125 10) 117 10) 91 9) :=
  Verified.batch (n := 1606) (t := part281Word) (b := (above (below (below full 125 10) 117 10) 91 9)) (by decide +kernel)

end
end Thomson18.Strong
