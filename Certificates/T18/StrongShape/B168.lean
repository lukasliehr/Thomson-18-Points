import T18.StrongShape.B166

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3942 leaf positions. -/
theorem part877_ok : Verified part877 (below (below (below (above (above (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 144 23) 69 8) 4 22) 151 23) :=
  Verified.batch (n := 3942) (t := part877Word) (b := (below (below (below (above (above (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 144 23) 69 8) 4 22) 151 23)) (by decide +kernel)

end
end Thomson18.Strong
