import T18.StrongShape.B050

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4788 leaf positions. -/
theorem part546_ok : Verified part546 (above (below (above (below (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 45 8) 17 23) :=
  Verified.batch (n := 4788) (t := part546Word) (b := (above (below (above (below (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 45 8) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
