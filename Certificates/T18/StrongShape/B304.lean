import T18.StrongShape.B302

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5485 leaf positions. -/
theorem part47_ok : Verified part47 (above (below (below (below (below (below (below full 131 17) 29 10) 6 9) 87 9) 17 9) 4 22) 75 22) :=
  Verified.batch (n := 2748) (t := part47Word) (b := (above (below (below (below (below (below (below full 131 17) 29 10) 6 9) 87 9) 17 9) 4 22) 75 22)) (by decide +kernel)
theorem part212_ok : Verified part212 (below (above (above (below (above (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 97 21) 79 11) 40 11) 91 8) :=
  Verified.batch (n := 2737) (t := part212Word) (b := (below (above (above (below (above (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 97 21) 79 11) 40 11) 91 8)) (by decide +kernel)

end
end Thomson18.Strong
