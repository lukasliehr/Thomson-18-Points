import T18.StrongShape.B344

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4094 leaf positions. -/
theorem part41_ok : Verified part41 (above (below (below (above (below full 17 12) 21 22) 33 10) 48 22) 19 22) :=
  Verified.batch (n := 2051) (t := part41Word) (b := (above (below (below (above (below full 17 12) 21 22) 33 10) 48 22) 19 22)) (by decide +kernel)
theorem part660_ok : Verified part660 (above (below (below full 103 9) 17 9) 133 9) :=
  Verified.batch (n := 2043) (t := part660Word) (b := (above (below (below full 103 9) 17 9) 133 9)) (by decide +kernel)

end
end Thomson18.Strong
