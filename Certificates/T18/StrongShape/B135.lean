import T18.StrongShape.B133

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4177 leaf positions. -/
theorem part735_ok : Verified part735 (below (below (below (below (below (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22) 69 22) 129 8) 22 23) 103 23) :=
  Verified.batch (n := 4177) (t := part735Word) (b := (below (below (below (below (below (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22) 69 22) 129 8) 22 23) 103 23)) (by decide +kernel)

end
end Thomson18.Strong
