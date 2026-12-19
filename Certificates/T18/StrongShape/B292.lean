import T18.StrongShape.B289

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2906 leaf positions. -/
theorem part759_ok : Verified part759 (below (above (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) :=
  Verified.batch (n := 2906) (t := part759Word) (b := (below (above (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23)) (by decide +kernel)

end
end Thomson18.Strong
