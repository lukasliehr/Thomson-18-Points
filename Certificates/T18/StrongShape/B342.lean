import T18.StrongShape.B339

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4230 leaf positions. -/
theorem part322_ok : Verified part322 (above (below (below (below (below (below (below (below (below full 87 11) 115 10) 136 9) 131 10) 75 22) 29 9) 38 22) 39 23) 113 22) :=
  Verified.batch (n := 2116) (t := part322Word) (b := (above (below (below (below (below (below (below (below (below full 87 11) 115 10) 136 9) 131 10) 75 22) 29 9) 38 22) 39 23) 113 22)) (by decide +kernel)
theorem part702_ok : Verified part702 (below (below (below (below (below (below (below (below (below (below full 117 13) 48 12) 9 10) 142 10) 92 9) 133 8) 6 23) 60 7) 129 23) 103 9) :=
  Verified.batch (n := 2114) (t := part702Word) (b := (below (below (below (below (below (below (below (below (below (below full 117 13) 48 12) 9 10) 142 10) 92 9) 133 8) 6 23) 60 7) 129 23) 103 9)) (by decide +kernel)

end
end Thomson18.Strong
