import T18.StrongShape.B293

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2890 leaf positions. -/
theorem part293_ok : Verified part293 (above (below (below (above (below (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22) 60 8) 41 24) 141 8) 114 8) :=
  Verified.batch (n := 2890) (t := part293Word) (b := (above (below (below (above (below (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22) 60 8) 41 24) 141 8) 114 8)) (by decide +kernel)

end
end Thomson18.Strong
