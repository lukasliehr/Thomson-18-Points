import T18.StrongShape.B357

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5472 leaf positions. -/
theorem part391_ok : Verified part391 (above (below (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23) 69 22) :=
  Verified.batch (n := 1838) (t := part391Word) (b := (above (below (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23) 69 22)) (by decide +kernel)
theorem part863_ok : Verified part863 (above full 49 10) :=
  Verified.batch (n := 1828) (t := part863Word) (b := (above full 49 10)) (by decide +kernel)
theorem part206_ok : Verified part206 (below (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) :=
  Verified.batch (n := 1806) (t := part206Word) (b := (below (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10)) (by decide +kernel)

end
end Thomson18.Strong
