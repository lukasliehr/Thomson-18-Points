import T18.StrongShape.B394

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4768 leaf positions. -/
theorem part880_ok : Verified part880 (above (above (above (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 144 23) 69 8) :=
  Verified.batch (n := 970) (t := part880Word) (b := (above (above (above (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 144 23) 69 8)) (by decide +kernel)
theorem part718_ok : Verified part718 (above full 34 9) :=
  Verified.batch (n := 954) (t := part718Word) (b := (above full 34 9)) (by decide +kernel)
theorem part108_ok : Verified part108 (above (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23) :=
  Verified.batch (n := 953) (t := part108Word) (b := (above (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23)) (by decide +kernel)
theorem part312_ok : Verified part312 (above (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22) :=
  Verified.batch (n := 946) (t := part312Word) (b := (above (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22)) (by decide +kernel)
theorem part519_ok : Verified part519 (above (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) :=
  Verified.batch (n := 945) (t := part519Word) (b := (above (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22)) (by decide +kernel)

end
end Thomson18.Strong
