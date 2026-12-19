import T18.StrongShape.B139

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4123 leaf positions. -/
theorem part893_ok : Verified part893 (below (above (below (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23) 117 23) 87 23) :=
  Verified.batch (n := 4123) (t := part893Word) (b := (below (above (below (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23) 117 23) 87 23)) (by decide +kernel)

end
end Thomson18.Strong
