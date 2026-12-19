import T18.StrongShape.B304

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5409 leaf positions. -/
theorem part881_ok : Verified part881 (below (above (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) :=
  Verified.batch (n := 2706) (t := part881Word) (b := (below (above (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22)) (by decide +kernel)
theorem part522_ok : Verified part522 (above (above (below (below (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 45 8) 17 22) 105 22) :=
  Verified.batch (n := 2703) (t := part522Word) (b := (above (above (below (below (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 45 8) 17 22) 105 22)) (by decide +kernel)

end
end Thomson18.Strong
