import T18.StrongShape.B184

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3747 leaf positions. -/
theorem part561_ok : Verified part561 (above (below (below (below (below (below (below full 143 22) 118 11) 92 9) 94 23) 147 23) 33 23) 113 23) :=
  Verified.batch (n := 3747) (t := part561Word) (b := (above (below (below (below (below (below (below full 143 22) 118 11) 92 9) 94 23) 147 23) 33 23) 113 23)) (by decide +kernel)

end
end Thomson18.Strong
