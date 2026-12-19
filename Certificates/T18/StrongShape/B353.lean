import T18.StrongShape.B349

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3880 leaf positions. -/
theorem part757_ok : Verified part757 (above (above (above (below (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23) 68 23) 133 23) 39 23) :=
  Verified.batch (n := 1944) (t := part757Word) (b := (above (above (above (below (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23) 68 23) 133 23) 39 23)) (by decide +kernel)
theorem part829_ok : Verified part829 (above (below (below (below (below (below (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9) 62 22) 20 22) 38 23) 39 23) 113 23) :=
  Verified.batch (n := 1936) (t := part829Word) (b := (above (below (below (below (below (below (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9) 62 22) 20 22) 38 23) 39 23) 113 23)) (by decide +kernel)

end
end Thomson18.Strong
