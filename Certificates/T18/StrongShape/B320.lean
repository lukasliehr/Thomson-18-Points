import T18.StrongShape.B317

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4896 leaf positions. -/
theorem part453_ok : Verified part453 (above (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) :=
  Verified.batch (n := 2449) (t := part453Word) (b := (above (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9)) (by decide +kernel)
theorem part78_ok : Verified part78 (above (below (above (below (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 112 23) 73 8) 121 23) :=
  Verified.batch (n := 2447) (t := part78Word) (b := (above (below (above (below (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 112 23) 73 8) 121 23)) (by decide +kernel)

end
end Thomson18.Strong
