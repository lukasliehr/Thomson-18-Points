import T18.StrongShape.B328

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4576 leaf positions. -/
theorem part290_ok : Verified part290 (below (below (below (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22) 60 8) 141 8) :=
  Verified.batch (n := 2289) (t := part290Word) (b := (below (below (below (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22) 60 8) 141 8)) (by decide +kernel)
theorem part513_ok : Verified part513 (above (below (below (below (below (above (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 146 23) 17 23) 152 22) 62 22) 105 23) :=
  Verified.batch (n := 2287) (t := part513Word) (b := (above (below (below (below (below (above (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 146 23) 17 23) 152 22) 62 22) 105 23)) (by decide +kernel)

end
end Thomson18.Strong
