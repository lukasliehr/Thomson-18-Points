import T18.StrongShape.B277

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2997 leaf positions. -/
theorem part422_ok : Verified part422 (below (below (below (below (below (below (above (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 59 9) 141 22) 150 22) 152 22) 117 22) 17 23) :=
  Verified.batch (n := 2997) (t := part422Word) (b := (below (below (below (below (below (below (above (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 59 9) 141 22) 150 22) 152 22) 117 22) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
