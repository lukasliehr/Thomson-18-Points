import T18.StrongShape.B404

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5531 leaf positions. -/
theorem part168_ok : Verified part168 (above (below (below (above (below (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22) 48 23) 17 23) 1 22) 152 23) :=
  Verified.batch (n := 702) (t := part168Word) (b := (above (below (below (above (below (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22) 48 23) 17 23) 1 22) 152 23)) (by decide +kernel)
theorem part152_ok : Verified part152 (above (above (below (below (below (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10) 142 10) 149 22) 37 23) 4 22) :=
  Verified.batch (n := 694) (t := part152Word) (b := (above (above (below (below (below (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10) 142 10) 149 22) 37 23) 4 22)) (by decide +kernel)
theorem part448_ok : Verified part448 (above (above (below (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23) 136 23) 66 22) :=
  Verified.batch (n := 693) (t := part448Word) (b := (above (above (below (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23) 136 23) 66 22)) (by decide +kernel)
theorem part110_ok : Verified part110 (above (below (below (below (below (below (below (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22) 152 23) 17 23) 33 22) 149 22) 82 7) 4 23) :=
  Verified.batch (n := 693) (t := part110Word) (b := (above (below (below (below (below (below (below (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22) 152 23) 17 23) 33 22) 149 22) 82 7) 4 23)) (by decide +kernel)
theorem part160_ok : Verified part160 (above (below (below (below (below (below (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 23) 152 23) 82 8) 1 22) 149 22) :=
  Verified.batch (n := 692) (t := part160Word) (b := (above (below (below (below (below (below (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 23) 152 23) 82 8) 1 22) 149 22)) (by decide +kernel)
theorem part56_ok : Verified part56 (above (above (below (below (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 59 8) 112 23) 62 23) :=
  Verified.batch (n := 689) (t := part56Word) (b := (above (above (below (below (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 59 8) 112 23) 62 23)) (by decide +kernel)
theorem part325_ok : Verified part325 (above (below (below (below (below (below full 87 11) 115 10) 136 9) 131 10) 75 22) 29 9) :=
  Verified.batch (n := 688) (t := part325Word) (b := (above (below (below (below (below (below full 87 11) 115 10) 136 9) 131 10) 75 22) 29 9)) (by decide +kernel)
theorem part341_ok : Verified part341 (above (above (above (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 93 22) :=
  Verified.batch (n := 680) (t := part341Word) (b := (above (above (above (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 93 22)) (by decide +kernel)

end
end Thomson18.Strong
