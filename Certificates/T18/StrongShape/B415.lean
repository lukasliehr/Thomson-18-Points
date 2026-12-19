import T18.StrongShape.B412

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5525 leaf positions. -/
theorem part170_ok : Verified part170 (above (above (below (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22) 48 23) 17 23) :=
  Verified.batch (n := 414) (t := part170Word) (b := (above (above (below (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22) 48 23) 17 23)) (by decide +kernel)
theorem part727_ok : Verified part727 (above (below (below (below (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10) 97 9) 23 22) 8 9) :=
  Verified.batch (n := 413) (t := part727Word) (b := (above (below (below (below (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10) 97 9) 23 22) 8 9)) (by decide +kernel)
theorem part286_ok : Verified part286 (above (above (below (below (below full 8 22) 148 21) 5 22) 102 10) 124 22) :=
  Verified.batch (n := 411) (t := part286Word) (b := (above (above (below (below (below full 8 22) 148 21) 5 22) 102 10) 124 22)) (by decide +kernel)
theorem part577_ok : Verified part577 (above full 149 9) :=
  Verified.batch (n := 411) (t := part577Word) (b := (above full 149 9)) (by decide +kernel)
theorem part654_ok : Verified part654 (above (below (below (below (below (below (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) 60 22) 7 8) 10 22) 129 23) 67 8) :=
  Verified.batch (n := 408) (t := part654Word) (b := (above (below (below (below (below (below (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) 60 22) 7 8) 10 22) 129 23) 67 8)) (by decide +kernel)
theorem part308_ok : Verified part308 (above (below (below (above (below (below (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22) 138 22) 20 22) 136 23) 3 22) 69 22) :=
  Verified.batch (n := 408) (t := part308Word) (b := (above (below (below (above (below (below (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22) 138 22) 20 22) 136 23) 3 22) 69 22)) (by decide +kernel)
theorem part185_ok : Verified part185 (above (below (below (below (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22) 48 23) 152 23) 33 22) :=
  Verified.batch (n := 407) (t := part185Word) (b := (above (below (below (below (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22) 48 23) 152 23) 33 22)) (by decide +kernel)
theorem part49_ok : Verified part49 (above (below (below (below (below full 131 17) 29 10) 6 9) 87 9) 17 9) :=
  Verified.batch (n := 394) (t := part49Word) (b := (above (below (below (below (below full 131 17) 29 10) 6 9) 87 9) 17 9)) (by decide +kernel)
theorem part682_ok : Verified part682 (above (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) :=
  Verified.batch (n := 382) (t := part682Word) (b := (above (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8)) (by decide +kernel)
theorem part839_ok : Verified part839 (above (below (below (below (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9) 4 22) 20 22) 62 22) :=
  Verified.batch (n := 378) (t := part839Word) (b := (above (below (below (below (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9) 4 22) 20 22) 62 22)) (by decide +kernel)
theorem part344_ok : Verified part344 (above (above (below (below full 108 11) 20 12) 87 22) 93 22) :=
  Verified.batch (n := 378) (t := part344Word) (b := (above (above (below (below full 108 11) 20 12) 87 22) 93 22)) (by decide +kernel)
theorem part178_ok : Verified part178 (above (below (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23) 149 22) :=
  Verified.batch (n := 378) (t := part178Word) (b := (above (below (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23) 149 22)) (by decide +kernel)
theorem part765_ok : Verified part765 (above (below (above (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) :=
  Verified.batch (n := 373) (t := part765Word) (b := (above (below (above (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8)) (by decide +kernel)
theorem part777_ok : Verified part777 (above (below (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22) 20 22) :=
  Verified.batch (n := 370) (t := part777Word) (b := (above (below (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22) 20 22)) (by decide +kernel)

end
end Thomson18.Strong
