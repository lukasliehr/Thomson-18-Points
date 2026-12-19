import T18.StrongShape.B154

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4020 leaf positions. -/
theorem part429_ok : Verified part429 (above (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) :=
  Verified.batch (n := 4020) (t := part429Word) (b := (above (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23)) (by decide +kernel)

end
end Thomson18.Strong
