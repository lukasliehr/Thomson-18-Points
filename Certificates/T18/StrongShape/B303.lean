import T18.StrongShape.B300

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5514 leaf positions. -/
theorem part338_ok : Verified part338 (above (below (above (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 22 22) :=
  Verified.batch (n := 2765) (t := part338Word) (b := (above (below (above (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 22 22)) (by decide +kernel)
theorem part551_ok : Verified part551 (below (below (below (below (above (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 152 22) 75 22) 62 22) 117 22) :=
  Verified.batch (n := 2749) (t := part551Word) (b := (below (below (below (below (above (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 152 22) 75 22) 62 22) 117 22)) (by decide +kernel)

end
end Thomson18.Strong
