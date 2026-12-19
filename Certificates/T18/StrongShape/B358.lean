import T18.StrongShape.B356

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5556 leaf positions. -/
theorem part526_ok : Verified part526 (above (below (below (above (below (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 117 22) 152 22) 45 8) 105 22) :=
  Verified.batch (n := 1858) (t := part526Word) (b := (above (below (below (above (below (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 117 22) 152 22) 45 8) 105 22)) (by decide +kernel)
theorem part534_ok : Verified part534 (above (below (above (below (above (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 152 22) 80 22) 67 23) 150 23) :=
  Verified.batch (n := 1849) (t := part534Word) (b := (above (below (above (below (above (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 152 22) 80 22) 67 23) 150 23)) (by decide +kernel)
theorem part34_ok : Verified part34 (above (below (below (below (below (above (below (below full 17 12) 21 22) 19 22) 48 22) 150 23) 54 23) 33 10) 152 23) :=
  Verified.batch (n := 1849) (t := part34Word) (b := (above (below (below (below (below (above (below (below full 17 12) 21 22) 19 22) 48 22) 150 23) 54 23) 33 10) 152 23)) (by decide +kernel)

end
end Thomson18.Strong
