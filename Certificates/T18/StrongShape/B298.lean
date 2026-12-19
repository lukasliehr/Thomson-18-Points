import T18.StrongShape.B295

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5699 leaf positions. -/
theorem part248_ok : Verified part248 (above (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22) :=
  Verified.batch (n := 2863) (t := part248Word) (b := (above (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22)) (by decide +kernel)
theorem part632_ok : Verified part632 (above (below (below (below (below full 10 9) 146 9) 118 8) 48 8) 133 8) :=
  Verified.batch (n := 2836) (t := part632Word) (b := (above (below (below (below (below full 10 9) 146 9) 118 8) 48 8) 133 8)) (by decide +kernel)

end
end Thomson18.Strong
