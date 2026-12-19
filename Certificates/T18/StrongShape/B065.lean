import T18.StrongShape.B061

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4720 leaf positions. -/
theorem part752_ok : Verified part752 (below (above (below (below (below (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23) 68 23) 137 23) 133 23) 1 23) :=
  Verified.batch (n := 4720) (t := part752Word) (b := (below (above (below (below (below (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23) 68 23) 137 23) 133 23) 1 23)) (by decide +kernel)

end
end Thomson18.Strong
