import T18.StrongShape.B345

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4064 leaf positions. -/
theorem part379_ok : Verified part379 (below (below (above (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 0 22) 82 22) :=
  Verified.batch (n := 2032) (t := part379Word) (b := (below (below (above (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 0 22) 82 22)) (by decide +kernel)
theorem part778_ok : Verified part778 (above (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22) :=
  Verified.batch (n := 2032) (t := part778Word) (b := (above (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22)) (by decide +kernel)

end
end Thomson18.Strong
