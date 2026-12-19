import T18.StrongShape.B414

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5528 leaf positions. -/
theorem part867_ok : Verified part867 (above (above (below (below (below full 80 9) 122 22) 39 22) 144 22) 69 9) :=
  Verified.batch (n := 312) (t := part867Word) (b := (above (above (below (below (below full 80 9) 122 22) 39 22) 144 22) 69 9)) (by decide +kernel)
theorem part523_ok : Verified part523 (above (below (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 45 8) :=
  Verified.batch (n := 300) (t := part523Word) (b := (above (below (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 45 8)) (by decide +kernel)
theorem part538_ok : Verified part538 (above (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) :=
  Verified.batch (n := 299) (t := part538Word) (b := (above (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8)) (by decide +kernel)
theorem part855_ok : Verified part855 (above full 87 9) :=
  Verified.batch (n := 290) (t := part855Word) (b := (above full 87 9)) (by decide +kernel)
theorem part628_ok : Verified part628 (above (below full 17 10) 133 9) :=
  Verified.batch (n := 290) (t := part628Word) (b := (above (below full 17 10) 133 9)) (by decide +kernel)
theorem part536_ok : Verified part536 (above (above (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 152 22) :=
  Verified.batch (n := 289) (t := part536Word) (b := (above (above (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 152 22)) (by decide +kernel)
theorem part140_ok : Verified part140 (above (below (below (below (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23) 1 22) 17 23) 137 22) :=
  Verified.batch (n := 282) (t := part140Word) (b := (above (below (below (below (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23) 1 22) 17 23) 137 22)) (by decide +kernel)
theorem part688_ok : Verified part688 (above (above (below (below full 7 9) 88 8) 141 9) 129 8) :=
  Verified.batch (n := 268) (t := part688Word) (b := (above (above (below (below full 7 9) 88 8) 141 9) 129 8)) (by decide +kernel)
theorem part699_ok : Verified part699 (above (below (below full 117 14) 23 8) 37 8) :=
  Verified.batch (n := 259) (t := part699Word) (b := (above (below (below full 117 14) 23 8) 37 8)) (by decide +kernel)
theorem part356_ok : Verified part356 (above (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) :=
  Verified.batch (n := 258) (t := part356Word) (b := (above (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9)) (by decide +kernel)
theorem part161_ok : Verified part161 (above (below (below (below (below (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 23) 152 23) 82 8) 1 22) :=
  Verified.batch (n := 258) (t := part161Word) (b := (above (below (below (below (below (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 23) 152 23) 82 8) 1 22)) (by decide +kernel)
theorem part205_ok : Verified part205 (above full 59 9) :=
  Verified.batch (n := 257) (t := part205Word) (b := (above full 59 9)) (by decide +kernel)
theorem part197_ok : Verified part197 (above (below full 117 11) 92 10) :=
  Verified.batch (n := 252) (t := part197Word) (b := (above (below full 117 11) 92 10)) (by decide +kernel)
theorem part717_ok : Verified part717 (above (below full 34 9) 7 8) :=
  Verified.batch (n := 249) (t := part717Word) (b := (above (below full 34 9) 7 8)) (by decide +kernel)
theorem part645_ok : Verified part645 (above (below (below (below (below (below full 33 10) 69 18) 138 10) 97 8) 8 8) 19 22) :=
  Verified.batch (n := 249) (t := part645Word) (b := (above (below (below (below (below (below full 33 10) 69 18) 138 10) 97 8) 8 8) 19 22)) (by decide +kernel)
theorem part532_ok : Verified part532 (below (below (above (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 152 22) 80 22) :=
  Verified.batch (n := 247) (t := part532Word) (b := (below (below (above (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 152 22) 80 22)) (by decide +kernel)
theorem part550_ok : Verified part550 (above (below (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 75 22) :=
  Verified.batch (n := 242) (t := part550Word) (b := (above (below (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 75 22)) (by decide +kernel)
theorem part527_ok : Verified part527 (above (below (above (below (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 117 22) 152 22) 45 8) :=
  Verified.batch (n := 237) (t := part527Word) (b := (above (below (above (below (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 117 22) 152 22) 45 8)) (by decide +kernel)
theorem part475_ok : Verified part475 (above (below (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 54 22) :=
  Verified.batch (n := 235) (t := part475Word) (b := (above (below (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 54 22)) (by decide +kernel)
theorem part811_ok : Verified part811 (above (below (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 20 22) :=
  Verified.batch (n := 228) (t := part811Word) (b := (above (below (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 20 22)) (by decide +kernel)
theorem part617_ok : Verified part617 (above (below (below (below full 137 13) 99 11) 17 9) 114 10) :=
  Verified.batch (n := 227) (t := part617Word) (b := (above (below (below (below full 137 13) 99 11) 17 9) 114 10)) (by decide +kernel)

end
end Thomson18.Strong
