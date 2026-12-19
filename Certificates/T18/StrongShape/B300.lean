import T18.StrongShape.B297

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5627 leaf positions. -/
theorem part252_ok : Verified part252 (above (below (below (below (below (above (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 143 23) 138 22) 33 22) 1 22) 48 23) :=
  Verified.batch (n := 2814) (t := part252Word) (b := (above (below (below (below (below (above (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 143 23) 138 22) 33 22) 1 22) 48 23)) (by decide +kernel)
theorem part166_ok : Verified part166 (below (below (below (below (above (below (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22) 48 23) 17 23) 1 22) 152 23) 133 23) :=
  Verified.batch (n := 2813) (t := part166Word) (b := (below (below (below (below (above (below (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22) 48 23) 17 23) 1 22) 152 23) 133 23)) (by decide +kernel)

end
end Thomson18.Strong
