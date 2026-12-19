import T18.StrongShape.B321

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4731 leaf positions. -/
theorem part571_ok : Verified part571 (below (below (below (below (below (below full 149 9) 9 9) 144 8) 115 22) 82 8) 103 9) :=
  Verified.batch (n := 2369) (t := part571Word) (b := (below (below (below (below (below (below full 149 9) 9 9) 144 8) 115 22) 82 8) 103 9)) (by decide +kernel)
theorem part476_ok : Verified part476 (below (above (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 17 22) :=
  Verified.batch (n := 2362) (t := part476Word) (b := (below (above (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 17 22)) (by decide +kernel)

end
end Thomson18.Strong
