import T18.StrongShape.B323

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4704 leaf positions. -/
theorem part182_ok : Verified part182 (above (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) :=
  Verified.batch (n := 2359) (t := part182Word) (b := (above (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9)) (by decide +kernel)
theorem part179_ok : Verified part179 (above (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23) :=
  Verified.batch (n := 2345) (t := part179Word) (b := (above (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23)) (by decide +kernel)

end
end Thomson18.Strong
