import T18.StrongShape.B335

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4339 leaf positions. -/
theorem part414_ok : Verified part414 (above (above (above full 129 9) 105 22) 3 22) :=
  Verified.batch (n := 2170) (t := part414Word) (b := (above (above (above full 129 9) 105 22) 3 22)) (by decide +kernel)
theorem part468_ok : Verified part468 (above (below (below (below full 103 10) 94 9) 135 23) 133 9) :=
  Verified.batch (n := 2169) (t := part468Word) (b := (above (below (below (below full 103 10) 94 9) 135 23) 133 9)) (by decide +kernel)

end
end Thomson18.Strong
