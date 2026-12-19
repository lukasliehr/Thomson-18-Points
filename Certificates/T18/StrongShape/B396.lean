import T18.StrongShape.B393

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4898 leaf positions. -/
theorem part638_ok : Verified part638 (above (below (below (below (below full 20 11) 49 10) 81 9) 103 9) 146 9) :=
  Verified.batch (n := 983) (t := part638Word) (b := (above (below (below (below (below full 20 11) 49 10) 81 9) 103 9) 146 9)) (by decide +kernel)
theorem part713_ok : Verified part713 (below (below (below full 34 9) 7 8) 126 10) :=
  Verified.batch (n := 980) (t := part713Word) (b := (below (below (below full 34 9) 7 8) 126 10)) (by decide +kernel)
theorem part303_ok : Verified part303 (above (below full 121 22) 88 9) :=
  Verified.batch (n := 980) (t := part303Word) (b := (above (below full 121 22) 88 9)) (by decide +kernel)
theorem part823_ok : Verified part823 (above (below (below (below (below (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 20 22) 62 22) 6 9) 38 23) :=
  Verified.batch (n := 978) (t := part823Word) (b := (above (below (below (below (below (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 20 22) 62 22) 6 9) 38 23)) (by decide +kernel)
theorem part311_ok : Verified part311 (above (below (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22) 138 22) :=
  Verified.batch (n := 977) (t := part311Word) (b := (above (below (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22) 138 22)) (by decide +kernel)

end
end Thomson18.Strong
