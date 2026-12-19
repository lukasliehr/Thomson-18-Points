import T18.StrongShape.B406

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5659 leaf positions. -/
theorem part395_ok : Verified part395 (below (below (below (above (above (below (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 105 22) 67 22) 87 22) 98 22) 82 22) :=
  Verified.batch (n := 649) (t := part395Word) (b := (below (below (below (above (above (below (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 105 22) 67 22) 87 22) 98 22) 82 22)) (by decide +kernel)
theorem part228_ok : Verified part228 (above (below (below (below full 108 9) 131 9) 20 22) 75 22) :=
  Verified.batch (n := 637) (t := part228Word) (b := (above (below (below (below full 108 9) 131 9) 20 22) 75 22)) (by decide +kernel)
theorem part425_ok : Verified part425 (above (below (below (below (above (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 59 9) 141 22) 150 22) 152 22) :=
  Verified.batch (n := 634) (t := part425Word) (b := (above (below (below (below (above (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 59 9) 141 22) 150 22) 152 22)) (by decide +kernel)
theorem part371_ok : Verified part371 (above (above (below (above (below (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22) 105 22) 0 22) 5 23) 68 22) :=
  Verified.batch (n := 630) (t := part371Word) (b := (above (above (below (above (below (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22) 105 22) 0 22) 5 23) 68 22)) (by decide +kernel)
theorem part244_ok : Verified part244 (above (below (below (below (above (below (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22) 37 23) 4 23) 143 23) 151 23) 146 22) :=
  Verified.batch (n := 625) (t := part244Word) (b := (above (below (below (below (above (below (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22) 37 23) 4 23) 143 23) 151 23) 146 22)) (by decide +kernel)
theorem part600_ok : Verified part600 (above (below full 20 12) 135 22) :=
  Verified.batch (n := 624) (t := part600Word) (b := (above (below full 20 12) 135 22)) (by decide +kernel)
theorem part259_ok : Verified part259 (above (above (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 138 22) :=
  Verified.batch (n := 622) (t := part259Word) (b := (above (above (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 138 22)) (by decide +kernel)
theorem part365_ok : Verified part365 (above (below (below (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 143 22) :=
  Verified.batch (n := 621) (t := part365Word) (b := (above (below (below (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 143 22)) (by decide +kernel)
theorem part366_ok : Verified part366 (above (below (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) :=
  Verified.batch (n := 617) (t := part366Word) (b := (above (below (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22)) (by decide +kernel)

end
end Thomson18.Strong
