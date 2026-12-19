import T18.StrongShape.B337

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4294 leaf positions. -/
theorem part218_ok : Verified part218 (above (below (below (below full 37 9) 104 9) 6 21) 112 8) :=
  Verified.batch (n := 2150) (t := part218Word) (b := (above (below (below (below full 37 9) 104 9) 6 21) 112 8)) (by decide +kernel)
theorem part755_ok : Verified part755 (below (above (below (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23) 68 23) 133 23) :=
  Verified.batch (n := 2144) (t := part755Word) (b := (below (above (below (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23) 68 23) 133 23)) (by decide +kernel)

end
end Thomson18.Strong
