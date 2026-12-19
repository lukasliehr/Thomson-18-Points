import T18.StrongShape.B303

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5440 leaf positions. -/
theorem part890_ok : Verified part890 (above (below (below (below (below (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23) 117 23) 123 22) 108 22) 87 22) :=
  Verified.batch (n := 2723) (t := part890Word) (b := (above (below (below (below (below (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23) 117 23) 123 22) 108 22) 87 22)) (by decide +kernel)
theorem part173_ok : Verified part173 (below (below (below (below (below (below (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23) 149 22) 147 23) 4 23) 3 23) 48 23) :=
  Verified.batch (n := 2717) (t := part173Word) (b := (below (below (below (below (below (below (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23) 149 22) 147 23) 4 23) 3 23) 48 23)) (by decide +kernel)

end
end Thomson18.Strong
