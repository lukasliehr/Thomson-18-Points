import T18.StrongShape.B095

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4494 leaf positions. -/
theorem part556_ok : Verified part556 (below (below (above (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 45 8) 17 22) :=
  Verified.batch (n := 4494) (t := part556Word) (b := (below (below (above (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 45 8) 17 22)) (by decide +kernel)

end
end Thomson18.Strong
