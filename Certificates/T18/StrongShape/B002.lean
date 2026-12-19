import T18.StrongArchive

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5083 leaf positions. -/
theorem part24_ok : Verified part24 (below (below full 87 10) 73 10) :=
  Verified.batch (n := 5083) (t := part24Word) (b := (below (below full 87 10) 73 10)) (by decide +kernel)

end
end Thomson18.Strong
