import T18.StrongShape.B379

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5105 leaf positions. -/
theorem part641_ok : Verified part641 (above (below full 20 11) 49 10) :=
  Verified.batch (n := 1291) (t := part641Word) (b := (above (below full 20 11) 49 10)) (by decide +kernel)
theorem part190_ok : Verified part190 (above (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22) :=
  Verified.batch (n := 1274) (t := part190Word) (b := (above (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22)) (by decide +kernel)
theorem part112_ok : Verified part112 (above (below (below (below (below (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22) 152 23) 17 23) 33 22) 149 22) :=
  Verified.batch (n := 1270) (t := part112Word) (b := (above (below (below (below (below (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22) 152 23) 17 23) 33 22) 149 22)) (by decide +kernel)
theorem part118_ok : Verified part118 (above (below (below (below (below (below (below (below (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23) 152 23) 3 22) 105 9) 62 23) 122 23) 133 23) 136 23) :=
  Verified.batch (n := 1270) (t := part118Word) (b := (above (below (below (below (below (below (below (below (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23) 152 23) 3 22) 105 9) 62 23) 122 23) 133 23) 136 23)) (by decide +kernel)

end
end Thomson18.Strong
