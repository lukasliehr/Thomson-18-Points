import T18.StrongShape.B382

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4823 leaf positions. -/
theorem part627_ok : Verified part627 (above (below (below full 17 10) 133 9) 103 8) :=
  Verified.batch (n := 1215) (t := part627Word) (b := (above (below (below full 17 10) 133 9) 103 8)) (by decide +kernel)
theorem part111_ok : Verified part111 (above (below (below (below (below (below (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22) 152 23) 17 23) 33 22) 149 22) 82 7) :=
  Verified.batch (n := 1208) (t := part111Word) (b := (above (below (below (below (below (below (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22) 152 23) 17 23) 33 22) 149 22) 82 7)) (by decide +kernel)
theorem part588_ok : Verified part588 (above (below (above (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 38 22) 75 22) :=
  Verified.batch (n := 1202) (t := part588Word) (b := (above (below (above (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 38 22) 75 22)) (by decide +kernel)
theorem part849_ok : Verified part849 (above (below (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9) 113 23) :=
  Verified.batch (n := 1198) (t := part849Word) (b := (above (below (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9) 113 23)) (by decide +kernel)

end
end Thomson18.Strong
