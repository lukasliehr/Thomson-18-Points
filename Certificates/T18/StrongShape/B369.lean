import T18.StrongShape.B366

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4756 leaf positions. -/
theorem part690_ok : Verified part690 (above full 7 9) :=
  Verified.batch (n := 1590) (t := part690Word) (b := (above full 7 9)) (by decide +kernel)
theorem part610_ok : Verified part610 (above (below (below (below (below full 74 12) 132 10) 92 10) 10 8) 82 8) :=
  Verified.batch (n := 1584) (t := part610Word) (b := (above (below (below (below (below full 74 12) 132 10) 92 10) 10 8) 82 8)) (by decide +kernel)
theorem part306_ok : Verified part306 (below (below (below (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22) 138 22) 20 22) :=
  Verified.batch (n := 1582) (t := part306Word) (b := (below (below (below (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22) 138 22) 20 22)) (by decide +kernel)

end
end Thomson18.Strong
