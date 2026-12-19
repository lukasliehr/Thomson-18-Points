import T18.StrongShape.B064

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4696 leaf positions. -/
theorem part916_ok : Verified part916 (below (below (below (below full 126 9) 18 21) 92 8) 11 8) :=
  Verified.batch (n := 4696) (t := part916Word) (b := (below (below (below (below full 126 9) 18 21) 92 8) 11 8)) (by decide +kernel)

end
end Thomson18.Strong
