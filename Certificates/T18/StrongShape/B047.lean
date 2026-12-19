import T18.StrongShape.B042

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4814 leaf positions. -/
theorem part86_ok : Verified part86 (below (below (below (below (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 1 22) 147 23) 4 23) :=
  Verified.batch (n := 4814) (t := part86Word) (b := (below (below (below (below (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 1 22) 147 23) 4 23)) (by decide +kernel)

end
end Thomson18.Strong
