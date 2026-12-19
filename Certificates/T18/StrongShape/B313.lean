import T18.StrongShape.B311

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5164 leaf positions. -/
theorem part464_ok : Verified part464 (below (below (below (below (below (below full 103 10) 94 9) 135 23) 133 9) 9 8) 126 10) :=
  Verified.batch (n := 2585) (t := part464Word) (b := (below (below (below (below (below (below full 103 10) 94 9) 135 23) 133 9) 9 8) 126 10)) (by decide +kernel)
theorem part739_ok : Verified part739 (above (below (below (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22) 69 22) 129 8) :=
  Verified.batch (n := 2579) (t := part739Word) (b := (above (below (below (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22) 69 22) 129 8)) (by decide +kernel)

end
end Thomson18.Strong
