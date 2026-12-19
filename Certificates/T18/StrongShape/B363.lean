import T18.StrongShape.B360

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5188 leaf positions. -/
theorem part458_ok : Verified part458 (below (below (above (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22) 108 23) :=
  Verified.batch (n := 1743) (t := part458Word) (b := (below (below (above (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22) 108 23)) (by decide +kernel)
theorem part405_ok : Verified part405 (above (below (above (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 98 22) 0 22) :=
  Verified.batch (n := 1724) (t := part405Word) (b := (above (below (above (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 98 22) 0 22)) (by decide +kernel)
theorem part751_ok : Verified part751 (below (below (below (below (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23) 68 23) 137 23) 133 23) :=
  Verified.batch (n := 1721) (t := part751Word) (b := (below (below (below (below (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23) 68 23) 137 23) 133 23)) (by decide +kernel)

end
end Thomson18.Strong
