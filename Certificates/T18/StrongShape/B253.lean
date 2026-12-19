import T18.StrongShape.B250

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3221 leaf positions. -/
theorem part333_ok : Verified part333 (below (below (below (above (below (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 22 23) 92 23) 105 23) :=
  Verified.batch (n := 3221) (t := part333Word) (b := (below (below (below (above (below (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 22 23) 92 23) 105 23)) (by decide +kernel)

end
end Thomson18.Strong
