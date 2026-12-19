import T18.StrongShape.B333

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4348 leaf positions. -/
theorem part242_ok : Verified part242 (above (below (below (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22) 37 23) 151 23) :=
  Verified.batch (n := 2175) (t := part242Word) (b := (above (below (below (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22) 37 23) 151 23)) (by decide +kernel)
theorem part501_ok : Verified part501 (below (below (below (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8) 105 23) 17 22) :=
  Verified.batch (n := 2173) (t := part501Word) (b := (below (below (below (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8) 105 23) 17 22)) (by decide +kernel)

end
end Thomson18.Strong
