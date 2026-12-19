import T18.StrongShape.B022

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4967 leaf positions. -/
theorem part274_ok : Verified part274 (above (below (below (below (above (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22) 151 23) :=
  Verified.batch (n := 4967) (t := part274Word) (b := (above (below (below (below (above (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22) 151 23)) (by decide +kernel)

end
end Thomson18.Strong
