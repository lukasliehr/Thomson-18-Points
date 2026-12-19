import T18.StrongShape.B237

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3291 leaf positions. -/
theorem part300_ok : Verified part300 (above (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) :=
  Verified.batch (n := 3291) (t := part300Word) (b := (above (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8)) (by decide +kernel)

end
end Thomson18.Strong
