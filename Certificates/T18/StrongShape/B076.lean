import T18.StrongShape.B072

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4651 leaf positions. -/
theorem part251_ok : Verified part251 (below (below (below (below (below (above (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 143 23) 138 22) 33 22) 1 22) 48 23) :=
  Verified.batch (n := 4651) (t := part251Word) (b := (below (below (below (below (below (above (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 143 23) 138 22) 33 22) 1 22) 48 23)) (by decide +kernel)

end
end Thomson18.Strong
