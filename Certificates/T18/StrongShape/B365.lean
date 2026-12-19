import T18.StrongShape.B361

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4985 leaf positions. -/
theorem part46_ok : Verified part46 (above (below (below (below (below (below (below (below full 131 17) 29 10) 6 9) 87 9) 17 9) 4 22) 75 22) 113 22) :=
  Verified.batch (n := 1693) (t := part46Word) (b := (above (below (below (below (below (below (below (below full 131 17) 29 10) 6 9) 87 9) 17 9) 4 22) 75 22) 113 22)) (by decide +kernel)
theorem part837_ok : Verified part837 (above (below (below (below (below (below (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9) 4 22) 20 22) 62 22) 113 22) 151 23) :=
  Verified.batch (n := 1656) (t := part837Word) (b := (above (below (below (below (below (below (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9) 4 22) 20 22) 62 22) 113 22) 151 23)) (by decide +kernel)
theorem part75_ok : Verified part75 (below (below (below (below (above (below (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 112 23) 73 8) 121 23) 125 10) 81 22) :=
  Verified.batch (n := 1636) (t := part75Word) (b := (below (below (below (below (above (below (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 112 23) 73 8) 121 23) 125 10) 81 22)) (by decide +kernel)

end
end Thomson18.Strong
