import T18.StrongShape.B035

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4871 leaf positions. -/
theorem part853_ok : Verified part853 (above (below (above (above (below full 87 9) 75 22) 38 23) 113 23) 80 23) :=
  Verified.batch (n := 4871) (t := part853Word) (b := (above (below (above (above (below full 87 9) 75 22) 38 23) 113 23) 80 23)) (by decide +kernel)

end
end Thomson18.Strong
