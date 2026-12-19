import T18.StrongShape.B305

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5423 leaf positions. -/
theorem part54_ok : Verified part54 (below (below (below (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 59 8) 112 23) :=
  Verified.batch (n := 2715) (t := part54Word) (b := (below (below (below (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 59 8) 112 23)) (by decide +kernel)
theorem part584_ok : Verified part584 (above (above (below (below (below (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 75 22) 38 22) 117 23) 144 23) :=
  Verified.batch (n := 2708) (t := part584Word) (b := (above (above (below (below (below (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 75 22) 38 22) 117 23) 144 23)) (by decide +kernel)

end
end Thomson18.Strong
