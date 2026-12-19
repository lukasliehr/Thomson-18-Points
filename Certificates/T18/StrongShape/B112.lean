import T18.StrongShape.B110

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4346 leaf positions. -/
theorem part61_ok : Verified part61 (above (below (above (above (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 141 23) 62 23) 112 23) :=
  Verified.batch (n := 4346) (t := part61Word) (b := (above (below (above (above (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 141 23) 62 23) 112 23)) (by decide +kernel)

end
end Thomson18.Strong
