import T18.StrongShape.B363

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4881 leaf positions. -/
theorem part402_ok : Verified part402 (above (below (below (below (below (above (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 98 22) 0 22) 22 22) 69 22) 138 22) :=
  Verified.batch (n := 1635) (t := part402Word) (b := (above (below (below (below (below (above (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 98 22) 0 22) 22 22) 69 22) 138 22)) (by decide +kernel)
theorem part831_ok : Verified part831 (above (below (below (below (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9) 62 22) 20 22) 38 23) :=
  Verified.batch (n := 1623) (t := part831Word) (b := (above (below (below (below (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9) 62 22) 20 22) 38 23)) (by decide +kernel)
theorem part89_ok : Verified part89 (above (below (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 1 22) :=
  Verified.batch (n := 1623) (t := part89Word) (b := (above (below (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 1 22)) (by decide +kernel)

end
end Thomson18.Strong
