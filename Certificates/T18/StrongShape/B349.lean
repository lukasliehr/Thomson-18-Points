import T18.StrongShape.B346

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4044 leaf positions. -/
theorem part455_ok : Verified part455 (below (above (below (below (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22) 79 23) 17 23) :=
  Verified.batch (n := 2027) (t := part455Word) (b := (below (above (below (below (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22) 79 23) 17 23)) (by decide +kernel)
theorem part347_ok : Verified part347 (below (below (below (below (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22) 23 23) 145 23) 55 8) :=
  Verified.batch (n := 2017) (t := part347Word) (b := (below (below (below (below (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22) 23 23) 145 23) 55 8)) (by decide +kernel)

end
end Thomson18.Strong
