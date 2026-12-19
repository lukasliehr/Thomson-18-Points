import T18.StrongShape.B355

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5528 leaf positions. -/
theorem part142_ok : Verified part142 (above (below (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23) 1 22) :=
  Verified.batch (n := 1844) (t := part142Word) (b := (above (below (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23) 1 22)) (by decide +kernel)
theorem part263_ok : Verified part263 (below (below (above (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22) 37 23) :=
  Verified.batch (n := 1842) (t := part263Word) (b := (below (below (above (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22) 37 23)) (by decide +kernel)
theorem part6_ok : Verified part6 (above (below (above (below (above (above (below (below full 75 22) 87 11) 117 22) 122 22) 115 9) 131 22) 39 22) 4 22) :=
  Verified.batch (n := 1842) (t := part6Word) (b := (above (below (above (below (above (above (below (below full 75 22) 87 11) 117 22) 122 22) 115 9) 131 22) 39 22) 4 22)) (by decide +kernel)

end
end Thomson18.Strong
