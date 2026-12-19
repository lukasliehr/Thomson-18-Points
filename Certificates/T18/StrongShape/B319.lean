import T18.StrongShape.B316

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4925 leaf positions. -/
theorem part562_ok : Verified part562 (above (below (below (below (below (below full 143 22) 118 11) 92 9) 94 23) 147 23) 33 23) :=
  Verified.batch (n := 2463) (t := part562Word) (b := (above (below (below (below (below (below full 143 22) 118 11) 92 9) 94 23) 147 23) 33 23)) (by decide +kernel)
theorem part262_ok : Verified part262 (above (above (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) :=
  Verified.batch (n := 2462) (t := part262Word) (b := (above (above (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23)) (by decide +kernel)

end
end Thomson18.Strong
