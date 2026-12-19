import T18.StrongShape.B176

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3855 leaf positions. -/
theorem part616_ok : Verified part616 (above (below (below (below (below full 137 13) 99 11) 17 9) 114 10) 151 22) :=
  Verified.batch (n := 3855) (t := part616Word) (b := (above (below (below (below (below full 137 13) 99 11) 17 9) 114 10) 151 22)) (by decide +kernel)

end
end Thomson18.Strong
