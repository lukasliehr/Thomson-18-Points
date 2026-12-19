import T18.StrongShape.B309

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5182 leaf positions. -/
theorem part234_ok : Verified part234 (above (below (below (below (above (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 87 23) 45 8) 17 23) :=
  Verified.batch (n := 2591) (t := part234Word) (b := (above (below (below (below (above (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 87 23) 45 8) 17 23)) (by decide +kernel)
theorem part488_ok : Verified part488 (above (below (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 146 23) :=
  Verified.batch (n := 2591) (t := part488Word) (b := (above (below (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 146 23)) (by decide +kernel)

end
end Thomson18.Strong
