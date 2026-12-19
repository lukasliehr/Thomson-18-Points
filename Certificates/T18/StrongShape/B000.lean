import T18.StrongArchive

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5089 leaf positions. -/
theorem part125_ok : Verified part125 (above (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23) :=
  Verified.batch (n := 5089) (t := part125Word) (b := (above (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
