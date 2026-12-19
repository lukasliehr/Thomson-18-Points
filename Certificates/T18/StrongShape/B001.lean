import T18.StrongArchive

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5086 leaf positions. -/
theorem part489_ok : Verified part489 (below (above (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 45 8) :=
  Verified.batch (n := 5086) (t := part489Word) (b := (below (above (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 45 8)) (by decide +kernel)

end
end Thomson18.Strong
