import T18.StrongShape.B144

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4087 leaf positions. -/
theorem part887_ok : Verified part887 (below (above (below (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 4 22) :=
  Verified.batch (n := 4087) (t := part887Word) (b := (below (above (below (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 4 22)) (by decide +kernel)

end
end Thomson18.Strong
