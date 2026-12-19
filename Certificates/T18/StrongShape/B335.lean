import T18.StrongShape.B331

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4356 leaf positions. -/
theorem part1_ok : Verified part1 (below (below (below (below full 75 22) 87 11) 117 22) 151 22) :=
  Verified.batch (n := 2181) (t := part1Word) (b := (below (below (below (below full 75 22) 87 11) 117 22) 151 22)) (by decide +kernel)
theorem part271_ok : Verified part271 (below (below (below (below (below (above (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22) 151 23) 37 23) :=
  Verified.batch (n := 2175) (t := part271Word) (b := (below (below (below (below (below (above (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22) 151 23) 37 23)) (by decide +kernel)

end
end Thomson18.Strong
