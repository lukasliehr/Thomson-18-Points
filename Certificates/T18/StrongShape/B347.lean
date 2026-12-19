import T18.StrongShape.B343

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4072 leaf positions. -/
theorem part96_ok : Verified part96 (above (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22) :=
  Verified.batch (n := 2039) (t := part96Word) (b := (above (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22)) (by decide +kernel)
theorem part3_ok : Verified part3 (below (above (below (below full 75 22) 87 11) 117 22) 122 22) :=
  Verified.batch (n := 2033) (t := part3Word) (b := (below (above (below (below full 75 22) 87 11) 117 22) 122 22)) (by decide +kernel)

end
end Thomson18.Strong
