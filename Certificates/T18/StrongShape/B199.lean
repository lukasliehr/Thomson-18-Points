import T18.StrongShape.B195

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3657 leaf positions. -/
theorem part675_ok : Verified part675 (below (below (below (below (below (below (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24) 9 23) 97 24) 121 22) 144 24) 114 8) :=
  Verified.batch (n := 3657) (t := part675Word) (b := (below (below (below (below (below (below (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24) 9 23) 97 24) 121 22) 144 24) 114 8)) (by decide +kernel)

end
end Thomson18.Strong
