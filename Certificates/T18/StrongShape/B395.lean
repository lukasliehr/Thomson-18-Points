import T18.StrongShape.B392

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4970 leaf positions. -/
theorem part131_ok : Verified part131 (above (below (below (below (below (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23) 137 22) 147 23) 149 22) 1 22) :=
  Verified.batch (n := 1019) (t := part131Word) (b := (above (below (below (below (below (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23) 137 22) 147 23) 149 22) 1 22)) (by decide +kernel)
theorem part559_ok : Verified part559 (above full 108 10) :=
  Verified.batch (n := 991) (t := part559Word) (b := (above full 108 10)) (by decide +kernel)
theorem part279_ok : Verified part279 (above (above (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) :=
  Verified.batch (n := 990) (t := part279Word) (b := (above (above (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22)) (by decide +kernel)
theorem part323_ok : Verified part323 (above (below (below (below (below (below (below (below full 87 11) 115 10) 136 9) 131 10) 75 22) 29 9) 38 22) 39 23) :=
  Verified.batch (n := 987) (t := part323Word) (b := (above (below (below (below (below (below (below (below full 87 11) 115 10) 136 9) 131 10) 75 22) 29 9) 38 22) 39 23)) (by decide +kernel)
theorem part255_ok : Verified part255 (above (below (above (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 143 23) 138 22) :=
  Verified.batch (n := 983) (t := part255Word) (b := (above (below (above (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 143 23) 138 22)) (by decide +kernel)

end
end Thomson18.Strong
