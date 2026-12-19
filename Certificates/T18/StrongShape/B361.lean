import T18.StrongShape.B359

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5406 leaf positions. -/
theorem part348_ok : Verified part348 (below (below (above (below (below (below (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22) 23 23) 145 23) 55 8) 136 22) 49 8) :=
  Verified.batch (n := 1803) (t := part348Word) (b := (below (below (above (below (below (below (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22) 23 23) 145 23) 55 8) 136 22) 49 8)) (by decide +kernel)
theorem part409_ok : Verified part409 (below (above (above (above (above (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 67 22) 82 23) :=
  Verified.batch (n := 1802) (t := part409Word) (b := (below (above (above (above (above (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 67 22) 82 23)) (by decide +kernel)
theorem part383_ok : Verified part383 (above (above (below (above (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 0 22) 82 22) 22 22) :=
  Verified.batch (n := 1801) (t := part383Word) (b := (above (above (below (above (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 0 22) 82 22) 22 22)) (by decide +kernel)

end
end Thomson18.Strong
