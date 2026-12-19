import T18.StrongShape.B373

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5673 leaf positions. -/
theorem part758_ok : Verified part758 (above (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23) :=
  Verified.batch (n := 1441) (t := part758Word) (b := (above (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23)) (by decide +kernel)
theorem part104_ok : Verified part104 (above (below (below (below (below (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23) 1 22) 17 23) 82 8) 4 22) :=
  Verified.batch (n := 1422) (t := part104Word) (b := (above (below (below (below (below (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23) 1 22) 17 23) 82 8) 4 22)) (by decide +kernel)
theorem part380_ok : Verified part380 (below (below (below (above (below (above (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 0 22) 82 22) 22 22) 98 22) 5 22) :=
  Verified.batch (n := 1407) (t := part380Word) (b := (below (below (below (above (below (above (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 0 22) 82 22) 22 22) 98 22) 5 22)) (by decide +kernel)
theorem part428_ok : Verified part428 (above (above (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 59 9) :=
  Verified.batch (n := 1403) (t := part428Word) (b := (above (above (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 59 9)) (by decide +kernel)

end
end Thomson18.Strong
