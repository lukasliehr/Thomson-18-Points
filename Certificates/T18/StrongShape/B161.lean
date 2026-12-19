import T18.StrongShape.B158

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3991 leaf positions. -/
theorem part386_ok : Verified part386 (below (below (below (below (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23) 69 22) 82 23) 138 22) :=
  Verified.batch (n := 3991) (t := part386Word) (b := (below (below (below (below (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23) 69 22) 82 23) 138 22)) (by decide +kernel)

end
end Thomson18.Strong
