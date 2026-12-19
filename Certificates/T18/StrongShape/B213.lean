import T18.StrongShape.B210

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3521 leaf positions. -/
theorem part291_ok : Verified part291 (above (below (below (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22) 60 8) 141 8) :=
  Verified.batch (n := 3521) (t := part291Word) (b := (above (below (below (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22) 60 8) 141 8)) (by decide +kernel)

end
end Thomson18.Strong
