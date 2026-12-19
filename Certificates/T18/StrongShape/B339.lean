import T18.StrongShape.B336

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4310 leaf positions. -/
theorem part83_ok : Verified part83 (above (above (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) :=
  Verified.batch (n := 2158) (t := part83Word) (b := (above (above (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23)) (by decide +kernel)
theorem part793_ok : Verified part793 (above (below (below (below (below (below (above (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23) 122 8) 93 22) 39 22) 81 22) 20 22) 151 23) :=
  Verified.batch (n := 2152) (t := part793Word) (b := (above (below (below (below (below (below (above (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23) 122 8) 93 22) 39 22) 81 22) 20 22) 151 23)) (by decide +kernel)

end
end Thomson18.Strong
