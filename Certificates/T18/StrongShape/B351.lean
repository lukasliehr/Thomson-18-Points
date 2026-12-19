import T18.StrongShape.B348

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3962 leaf positions. -/
theorem part154_ok : Verified part154 (above (below (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10) 142 10) :=
  Verified.batch (n := 1982) (t := part154Word) (b := (above (below (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10) 142 10)) (by decide +kernel)
theorem part394_ok : Verified part394 (below (above (below (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 105 22) 67 22) :=
  Verified.batch (n := 1980) (t := part394Word) (b := (below (above (below (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 105 22) 67 22)) (by decide +kernel)

end
end Thomson18.Strong
