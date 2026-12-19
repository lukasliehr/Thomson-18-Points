import T18.StrongShape.B314

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5026 leaf positions. -/
theorem part116_ok : Verified part116 (above (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22) :=
  Verified.batch (n := 2522) (t := part116Word) (b := (above (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22)) (by decide +kernel)
theorem part431_ok : Verified part431 (below (below (below (above (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 141 23) 108 23) :=
  Verified.batch (n := 2504) (t := part431Word) (b := (below (below (below (above (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 141 23) 108 23)) (by decide +kernel)

end
end Thomson18.Strong
