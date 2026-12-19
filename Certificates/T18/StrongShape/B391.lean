import T18.StrongShape.B388

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5512 leaf positions. -/
theorem part163_ok : Verified part163 (above (below (below (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 23) 152 23) :=
  Verified.batch (n := 1109) (t := part163Word) (b := (above (below (below (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 23) 152 23)) (by decide +kernel)
theorem part87_ok : Verified part87 (above (below (below (below (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 1 22) 147 23) 4 23) :=
  Verified.batch (n := 1108) (t := part87Word) (b := (above (below (below (below (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 1 22) 147 23) 4 23)) (by decide +kernel)
theorem part569_ok : Verified part569 (above (below (above full 143 22) 118 12) 94 22) :=
  Verified.batch (n := 1105) (t := part569Word) (b := (above (below (above full 143 22) 118 12) 94 22)) (by decide +kernel)
theorem part57_ok : Verified part57 (above (below (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 59 8) :=
  Verified.batch (n := 1099) (t := part57Word) (b := (above (below (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 59 8)) (by decide +kernel)
theorem part463_ok : Verified part463 (above full 98 10) :=
  Verified.batch (n := 1091) (t := part463Word) (b := (above full 98 10)) (by decide +kernel)

end
end Thomson18.Strong
