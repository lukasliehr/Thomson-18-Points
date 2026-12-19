import T18.StrongShape.B148

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4060 leaf positions. -/
theorem part884_ok : Verified part884 (below (below (below (below (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 123 22) 4 22) :=
  Verified.batch (n := 4060) (t := part884Word) (b := (below (below (below (below (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 123 22) 4 22)) (by decide +kernel)

end
end Thomson18.Strong
