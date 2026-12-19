import T18.StrongShape.B141

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4119 leaf positions. -/
theorem part264_ok : Verified part264 (above (below (above (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22) 37 23) :=
  Verified.batch (n := 4119) (t := part264Word) (b := (above (below (above (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22) 37 23)) (by decide +kernel)

end
end Thomson18.Strong
