import T18.StrongShape.B191

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3706 leaf positions. -/
theorem part443_ok : Verified part443 (above (below (below (below (below (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23) 136 23) 152 22) 150 22) 17 23) :=
  Verified.batch (n := 3706) (t := part443Word) (b := (above (below (below (below (below (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23) 136 23) 152 22) 150 22) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
