import T18.StrongShape.B012

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5006 leaf positions. -/
theorem part637_ok : Verified part637 (below (below (below (below (below full 20 11) 49 10) 81 9) 103 9) 146 9) :=
  Verified.batch (n := 5006) (t := part637Word) (b := (below (below (below (below (below full 20 11) 49 10) 81 9) 103 9) 146 9)) (by decide +kernel)

end
end Thomson18.Strong
