import T18.StrongShape.B313

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5058 leaf positions. -/
theorem part477_ok : Verified part477 (below (above (above (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 17 22) 22 22) :=
  Verified.batch (n := 2533) (t := part477Word) (b := (below (above (above (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 17 22) 22 22)) (by decide +kernel)
theorem part260_ok : Verified part260 (below (below (above (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 37 23) :=
  Verified.batch (n := 2525) (t := part260Word) (b := (below (below (above (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 37 23)) (by decide +kernel)

end
end Thomson18.Strong
