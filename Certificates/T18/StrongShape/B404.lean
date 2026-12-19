import T18.StrongShape.B401

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5436 leaf positions. -/
theorem part668_ok : Verified part668 (above (above (below (below (above (below (below full 122 12) 39 22) 80 22) 69 9) 1 23) 136 22) 115 8) :=
  Verified.batch (n := 785) (t := part668Word) (b := (above (above (below (below (above (below (below full 122 12) 39 22) 80 22) 69 9) 1 23) 136 22) 115 8)) (by decide +kernel)
theorem part841_ok : Verified part841 (above (below (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9) 4 22) :=
  Verified.batch (n := 779) (t := part841Word) (b := (above (below (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9) 4 22)) (by decide +kernel)
theorem part766_ok : Verified part766 (above (above (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) :=
  Verified.batch (n := 778) (t := part766Word) (b := (above (above (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8)) (by decide +kernel)
theorem part62_ok : Verified part62 (above (above (above (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 141 23) 62 23) :=
  Verified.batch (n := 776) (t := part62Word) (b := (above (above (above (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 141 23) 62 23)) (by decide +kernel)
theorem part899_ok : Verified part899 (above (below (below (below (below (below (below (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22) 4 22) 20 22) 151 22) 38 22) 108 21) 92 22) :=
  Verified.batch (n := 775) (t := part899Word) (b := (above (below (below (below (below (below (below (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22) 4 22) 20 22) 151 22) 38 22) 108 21) 92 22)) (by decide +kernel)
theorem part398_ok : Verified part398 (above (above (above (below (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 105 22) 67 22) 87 22) :=
  Verified.batch (n := 773) (t := part398Word) (b := (above (above (above (below (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 105 22) 67 22) 87 22)) (by decide +kernel)
theorem part373_ok : Verified part373 (above (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22) :=
  Verified.batch (n := 770) (t := part373Word) (b := (above (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22)) (by decide +kernel)

end
end Thomson18.Strong
