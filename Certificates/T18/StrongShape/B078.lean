import T18.StrongShape.B077

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4629 leaf positions. -/
theorem part719_ok : Verified part719 (below (below full 49 22) 44 10) :=
  Verified.batch (n := 4629) (t := part719Word) (b := (below (below full 49 22) 44 10)) (by decide +kernel)

end
end Thomson18.Strong
