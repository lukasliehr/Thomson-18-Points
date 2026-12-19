import T18.StrongShape.B409

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5348 leaf positions. -/
theorem part268_ok : Verified part268 (above (above (below (below (above (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 151 23) 4 23) 37 23) 138 22) :=
  Verified.batch (n := 555) (t := part268Word) (b := (above (above (below (below (above (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 151 23) 4 23) 37 23) 138 22)) (by decide +kernel)
theorem part790_ok : Verified part790 (above (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) :=
  Verified.batch (n := 546) (t := part790Word) (b := (above (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23)) (by decide +kernel)
theorem part51_ok : Verified part51 (above (below (below full 131 17) 29 10) 6 9) :=
  Verified.batch (n := 542) (t := part51Word) (b := (above (below (below full 131 17) 29 10) 6 9)) (by decide +kernel)
theorem part846_ok : Verified part846 (above (below (below (below (below (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9) 113 23) 62 22) 4 22) 6 9) :=
  Verified.batch (n := 538) (t := part846Word) (b := (above (below (below (below (below (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9) 113 23) 62 22) 4 22) 6 9)) (by decide +kernel)
theorem part657_ok : Verified part657 (above (below (below (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) 60 22) 7 8) :=
  Verified.batch (n := 534) (t := part657Word) (b := (above (below (below (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) 60 22) 7 8)) (by decide +kernel)
theorem part786_ok : Verified part786 (above (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) :=
  Verified.batch (n := 529) (t := part786Word) (b := (above (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8)) (by decide +kernel)
theorem part819_ok : Verified part819 (above (below (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9) 113 22) :=
  Verified.batch (n := 527) (t := part819Word) (b := (above (below (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9) 113 22)) (by decide +kernel)
theorem part528_ok : Verified part528 (above (above (below (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 117 22) 152 22) :=
  Verified.batch (n := 526) (t := part528Word) (b := (above (above (below (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 117 22) 152 22)) (by decide +kernel)
theorem part816_ok : Verified part816 (above (below (below (below (below (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9) 113 22) 20 22) 39 22) 29 8) :=
  Verified.batch (n := 526) (t := part816Word) (b := (above (below (below (below (below (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9) 113 22) 20 22) 39 22) 29 8)) (by decide +kernel)
theorem part150_ok : Verified part150 (above (below (below (above (below (below (below (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10) 142 10) 149 22) 37 23) 4 22) 152 22) 17 23) :=
  Verified.batch (n := 525) (t := part150Word) (b := (above (below (below (above (below (below (below (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10) 142 10) 149 22) 37 23) 4 22) 152 22) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
