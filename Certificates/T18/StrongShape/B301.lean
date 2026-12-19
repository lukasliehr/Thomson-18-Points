import T18.StrongShape.B299

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5608 leaf positions. -/
theorem part608_ok : Verified part608 (above (below (below (below (below (below (below full 74 12) 132 10) 92 10) 10 8) 82 8) 48 15) 141 9) :=
  Verified.batch (n := 2806) (t := part608Word) (b := (above (below (below (below (below (below (below full 74 12) 132 10) 92 10) 10 8) 82 8) 48 15) 141 9)) (by decide +kernel)
theorem part859_ok : Verified part859 (above (below (above (below (below full 49 10) 17 22) 139 22) 33 23) 39 23) :=
  Verified.batch (n := 2802) (t := part859Word) (b := (above (below (above (below (below full 49 10) 17 22) 139 22) 33 23) 39 23)) (by decide +kernel)

end
end Thomson18.Strong
