import T18.StrongShape.B362

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5115 leaf positions. -/
theorem part406_ok : Verified part406 (above (above (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 98 22) :=
  Verified.batch (n := 1710) (t := part406Word) (b := (above (above (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 98 22)) (by decide +kernel)
theorem part107_ok : Verified part107 (above (below (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23) 1 22) :=
  Verified.batch (n := 1704) (t := part107Word) (b := (above (below (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23) 1 22)) (by decide +kernel)
theorem part564_ok : Verified part564 (above (below (below (below full 143 22) 118 11) 92 9) 94 23) :=
  Verified.batch (n := 1701) (t := part564Word) (b := (above (below (below (below full 143 22) 118 11) 92 9) 94 23)) (by decide +kernel)

end
end Thomson18.Strong
