import T18.StrongShape.B352

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3819 leaf positions. -/
theorem part276_ok : Verified part276 (above (below (above (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) :=
  Verified.batch (n := 1913) (t := part276Word) (b := (above (below (above (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8)) (by decide +kernel)
theorem part909_ok : Verified part909 (above (below (above (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 92 23) :=
  Verified.batch (n := 1906) (t := part909Word) (b := (above (below (above (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 92 23)) (by decide +kernel)

end
end Thomson18.Strong
