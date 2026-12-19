import T18.StrongShape.B365

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4847 leaf positions. -/
theorem part605_ok : Verified part605 (below (below (below (below (below (below (below (below (below full 74 12) 132 10) 92 10) 10 8) 82 8) 48 15) 141 9) 29 23) 136 9) :=
  Verified.batch (n := 1622) (t := part605Word) (b := (below (below (below (below (below (below (below (below (below full 74 12) 132 10) 92 10) 10 8) 82 8) 48 15) 141 9) 29 23) 136 9)) (by decide +kernel)
theorem part407_ok : Verified part407 (below (above (above (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) :=
  Verified.batch (n := 1613) (t := part407Word) (b := (below (above (above (below (below full 129 9) 123 10) 3 22) 103 22) 105 22)) (by decide +kernel)
theorem part60_ok : Verified part60 (below (below (above (above (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 141 23) 62 23) 112 23) :=
  Verified.batch (n := 1612) (t := part60Word) (b := (below (below (above (above (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 141 23) 62 23) 112 23)) (by decide +kernel)

end
end Thomson18.Strong
