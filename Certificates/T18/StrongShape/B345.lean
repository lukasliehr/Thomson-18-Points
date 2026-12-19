import T18.StrongShape.B342

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4110 leaf positions. -/
theorem part305_ok : Verified part305 (below (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) :=
  Verified.batch (n := 2058) (t := part305Word) (b := (below (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22)) (by decide +kernel)
theorem part246_ok : Verified part246 (above (below (above (below (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22) 37 23) 4 23) 143 23) :=
  Verified.batch (n := 2052) (t := part246Word) (b := (above (below (above (below (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22) 37 23) 4 23) 143 23)) (by decide +kernel)

end
end Thomson18.Strong
