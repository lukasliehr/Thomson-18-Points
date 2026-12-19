import T18.StrongShape.B078

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4611 leaf positions. -/
theorem part2_ok : Verified part2 (above (below (below (below full 75 22) 87 11) 117 22) 151 22) :=
  Verified.batch (n := 4611) (t := part2Word) (b := (above (below (below (below full 75 22) 87 11) 117 22) 151 22)) (by decide +kernel)

end
end Thomson18.Strong
