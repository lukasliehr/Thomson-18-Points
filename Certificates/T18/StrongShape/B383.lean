import T18.StrongShape.B380

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4974 leaf positions. -/
theorem part866_ok : Verified part866 (above (below (above (below (below (below full 80 9) 122 22) 39 22) 144 22) 69 9) 75 22) :=
  Verified.batch (n := 1258) (t := part866Word) (b := (above (below (above (below (below (below full 80 9) 122 22) 39 22) 144 22) 69 9) 75 22)) (by decide +kernel)
theorem part888_ok : Verified part888 (above (above (below (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 4 22) :=
  Verified.batch (n := 1243) (t := part888Word) (b := (above (above (below (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 4 22)) (by decide +kernel)
theorem part284_ok : Verified part284 (below (below (below (below full 8 22) 148 21) 5 22) 102 10) :=
  Verified.batch (n := 1237) (t := part284Word) (b := (below (below (below (below full 8 22) 148 21) 5 22) 102 10)) (by decide +kernel)
theorem part452_ok : Verified part452 (above (above (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 66 23) :=
  Verified.batch (n := 1236) (t := part452Word) (b := (above (above (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 66 23)) (by decide +kernel)

end
end Thomson18.Strong
