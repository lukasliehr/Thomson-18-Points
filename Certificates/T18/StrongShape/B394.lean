import T18.StrongShape.B391

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5171 leaf positions. -/
theorem part427_ok : Verified part427 (above (below (above (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 59 9) 141 22) :=
  Verified.batch (n := 1044) (t := part427Word) (b := (above (below (above (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 59 9) 141 22)) (by decide +kernel)
theorem part670_ok : Verified part670 (above (above (below (below full 122 12) 39 22) 80 22) 69 9) :=
  Verified.batch (n := 1042) (t := part670Word) (b := (above (above (below (below full 122 12) 39 22) 80 22) 69 9)) (by decide +kernel)
theorem part535_ok : Verified part535 (above (above (below (above (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 152 22) 80 22) 67 23) :=
  Verified.batch (n := 1038) (t := part535Word) (b := (above (above (below (above (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 152 22) 80 22) 67 23)) (by decide +kernel)
theorem part408_ok : Verified part408 (below (above (above (above (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 67 22) :=
  Verified.batch (n := 1027) (t := part408Word) (b := (below (above (above (above (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 67 22)) (by decide +kernel)
theorem part265_ok : Verified part265 (above (above (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22) :=
  Verified.batch (n := 1020) (t := part265Word) (b := (above (above (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22)) (by decide +kernel)

end
end Thomson18.Strong
