import T18.StrongShape.B351

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3851 leaf positions. -/
theorem part669_ok : Verified part669 (above (below (above (below (below full 122 12) 39 22) 80 22) 69 9) 1 23) :=
  Verified.batch (n := 1927) (t := part669Word) (b := (above (below (above (below (below full 122 12) 39 22) 80 22) 69 9) 1 23)) (by decide +kernel)
theorem part199_ok : Verified part199 (below (below (below (below (below (below full 59 9) 37 10) 117 9) 8 22) 73 21) 102 10) :=
  Verified.batch (n := 1924) (t := part199Word) (b := (below (below (below (below (below (below full 59 9) 37 10) 117 9) 8 22) 73 21) 102 10)) (by decide +kernel)

end
end Thomson18.Strong
