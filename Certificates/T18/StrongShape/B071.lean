import T18.StrongShape.B068

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4673 leaf positions. -/
theorem part294_ok : Verified part294 (above (below (above (below (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22) 60 8) 41 24) 141 8) :=
  Verified.batch (n := 4673) (t := part294Word) (b := (above (below (above (below (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22) 60 8) 41 24) 141 8)) (by decide +kernel)

end
end Thomson18.Strong
