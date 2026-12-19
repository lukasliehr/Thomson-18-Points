import T18.StrongShape.B200

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3601 leaf positions. -/
theorem part800_ok : Verified part800 (below (below (below (below (below (below (below (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9) 62 22) 20 22) 81 22) 39 23) 6 9) 151 23) :=
  Verified.batch (n := 3601) (t := part800Word) (b := (below (below (below (below (below (below (below (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9) 62 22) 20 22) 81 22) 39 23) 6 9) 151 23)) (by decide +kernel)

end
end Thomson18.Strong
