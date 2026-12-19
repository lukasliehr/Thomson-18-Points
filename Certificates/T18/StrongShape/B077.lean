import T18.StrongShape.B074

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4643 leaf positions. -/
theorem part915_ok : Verified part915 (above full 80 9) :=
  Verified.batch (n := 4643) (t := part915Word) (b := (above full 80 9)) (by decide +kernel)

end
end Thomson18.Strong
