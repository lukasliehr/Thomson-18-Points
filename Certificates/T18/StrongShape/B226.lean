import T18.StrongShape.B224

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3432 leaf positions. -/
theorem part912_ok : Verified part912 (below (above (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 23) :=
  Verified.batch (n := 3432) (t := part912Word) (b := (below (above (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 23)) (by decide +kernel)

end
end Thomson18.Strong
