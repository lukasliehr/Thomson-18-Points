import T18.StrongShape.B260

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3187 leaf positions. -/
theorem part42_ok : Verified part42 (above (below (above (below full 17 12) 21 22) 33 10) 48 22) :=
  Verified.batch (n := 3187) (t := part42Word) (b := (above (below (above (below full 17 12) 21 22) 33 10) 48 22)) (by decide +kernel)

end
end Thomson18.Strong
