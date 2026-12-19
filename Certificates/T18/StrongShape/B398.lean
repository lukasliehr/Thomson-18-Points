import T18.StrongShape.B395

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5618 leaf positions. -/
theorem part65_ok : Verified part65 (below (below (below (above (below (below (below full 138 22) 117 13) 39 23) 4 22) 37 23) 59 8) 81 22) :=
  Verified.batch (n := 943) (t := part65Word) (b := (below (below (below (above (below (below (below full 138 22) 117 13) 39 23) 4 22) 37 23) 59 8) 81 22)) (by decide +kernel)
theorem part494_ok : Verified part494 (above (below (above (below (above (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 105 23) 17 23) 45 8) 149 23) :=
  Verified.batch (n := 938) (t := part494Word) (b := (above (below (above (below (above (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 105 23) 17 23) 45 8) 149 23)) (by decide +kernel)
theorem part444_ok : Verified part444 (above (below (below (below (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23) 136 23) 152 22) 150 22) :=
  Verified.batch (n := 937) (t := part444Word) (b := (above (below (below (below (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23) 136 23) 152 22) 150 22)) (by decide +kernel)
theorem part692_ok : Verified part692 (below (above (below (below (below (below (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8) 104 8) 97 21) 73 21) 102 9) 76 9) :=
  Verified.batch (n := 934) (t := part692Word) (b := (below (above (below (below (below (below (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8) 104 8) 97 21) 73 21) 102 9) 76 9)) (by decide +kernel)
theorem part419_ok : Verified part419 (above (below (above (below (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 117 22) 152 22) :=
  Verified.batch (n := 933) (t := part419Word) (b := (above (below (above (below (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 117 22) 152 22)) (by decide +kernel)
theorem part797_ok : Verified part797 (above (below (above (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23) 122 8) 93 22) :=
  Verified.batch (n := 933) (t := part797Word) (b := (above (below (above (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23) 122 8) 93 22)) (by decide +kernel)

end
end Thomson18.Strong
