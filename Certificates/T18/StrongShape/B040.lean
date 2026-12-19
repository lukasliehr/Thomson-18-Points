import T18.StrongShape.B037

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4867 leaf positions. -/
theorem part653_ok : Verified part653 (below (below (below (below (below (below (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) 60 22) 7 8) 10 22) 129 23) 67 8) :=
  Verified.batch (n := 4867) (t := part653Word) (b := (below (below (below (below (below (below (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) 60 22) 7 8) 10 22) 129 23) 67 8)) (by decide +kernel)

end
end Thomson18.Strong
