import T18.StrongShape.B168

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3918 leaf positions. -/
theorem part266_ok : Verified part266 (below (below (below (above (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 151 23) 4 23) 37 23) :=
  Verified.batch (n := 3918) (t := part266Word) (b := (below (below (below (above (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 151 23) 4 23) 37 23)) (by decide +kernel)

end
end Thomson18.Strong
