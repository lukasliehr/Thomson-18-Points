import T18.StrongShape.B234

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3331 leaf positions. -/
theorem part723_ok : Verified part723 (below (below (below (below (below (below (below (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10) 97 9) 23 22) 8 9) 135 24) 60 22) 55 9) :=
  Verified.batch (n := 3331) (t := part723Word) (b := (below (below (below (below (below (below (below (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10) 97 9) 23 22) 8 9) 135 24) 60 22) 55 9)) (by decide +kernel)

end
end Thomson18.Strong
