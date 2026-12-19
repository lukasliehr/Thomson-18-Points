import T18.StrongShape.B062

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4726 leaf positions. -/
theorem part787_ok : Verified part787 (below (below (above (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 117 23) 6 9) :=
  Verified.batch (n := 4726) (t := part787Word) (b := (below (below (above (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 117 23) 6 9)) (by decide +kernel)

end
end Thomson18.Strong
