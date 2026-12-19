import T18.StrongShape.B372

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4429 leaf positions. -/
theorem part377_ok : Verified part377 (above (below (above (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 143 23) 0 23) :=
  Verified.batch (n := 1483) (t := part377Word) (b := (above (below (above (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 143 23) 0 23)) (by decide +kernel)
theorem part593_ok : Verified part593 (above (below (above (above (below (below full 122 10) 69 10) 39 22) 136 22) 80 8) 38 22) :=
  Verified.batch (n := 1475) (t := part593Word) (b := (above (below (above (above (below (below full 122 10) 69 10) 39 22) 136 22) 80 8) 38 22)) (by decide +kernel)
theorem part646_ok : Verified part646 (above (below (below (below (below full 33 10) 69 18) 138 10) 97 8) 8 8) :=
  Verified.batch (n := 1471) (t := part646Word) (b := (above (below (below (below (below full 33 10) 69 18) 138 10) 97 8) 8 8)) (by decide +kernel)

end
end Thomson18.Strong
