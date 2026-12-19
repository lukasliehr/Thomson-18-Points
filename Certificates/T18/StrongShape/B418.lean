import T18.StrongShape.B415

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5600 leaf positions. -/
theorem part815_ok : Verified part815 (above (below (below (below (below (below (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9) 113 22) 20 22) 39 22) 29 8) 1 22) :=
  Verified.batch (n := 225) (t := part815Word) (b := (above (below (below (below (below (below (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9) 113 22) 20 22) 39 22) 29 8) 1 22)) (by decide +kernel)
theorem part843_ok : Verified part843 (below (below (below (below (below (below (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9) 113 23) 62 22) 4 22) 6 9) 17 22) :=
  Verified.batch (n := 222) (t := part843Word) (b := (below (below (below (below (below (below (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9) 113 23) 62 22) 4 22) 6 9) 17 22)) (by decide +kernel)
theorem part854_ok : Verified part854 (above (above (above (below full 87 9) 75 22) 38 23) 113 23) :=
  Verified.batch (n := 221) (t := part854Word) (b := (above (above (above (below full 87 9) 75 22) 38 23) 113 23)) (by decide +kernel)
theorem part595_ok : Verified part595 (above (below full 122 10) 69 10) :=
  Verified.batch (n := 217) (t := part595Word) (b := (above (below full 122 10) 69 10)) (by decide +kernel)
theorem part796_ok : Verified part796 (above (below (below (above (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23) 122 8) 93 22) 39 22) :=
  Verified.batch (n := 216) (t := part796Word) (b := (above (below (below (above (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23) 122 8) 93 22) 39 22)) (by decide +kernel)
theorem part611_ok : Verified part611 (above (below (below (below full 74 12) 132 10) 92 10) 10 8) :=
  Verified.batch (n := 210) (t := part611Word) (b := (above (below (below (below full 74 12) 132 10) 92 10) 10 8)) (by decide +kernel)
theorem part903_ok : Verified part903 (above (below (below (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22) 4 22) 20 22) :=
  Verified.batch (n := 208) (t := part903Word) (b := (above (below (below (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22) 4 22) 20 22)) (by decide +kernel)
theorem part596_ok : Verified part596 (above full 122 10) :=
  Verified.batch (n := 208) (t := part596Word) (b := (above full 122 10)) (by decide +kernel)
theorem part554_ok : Verified part554 (above (below (above (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 152 22) 75 22) :=
  Verified.batch (n := 206) (t := part554Word) (b := (above (below (above (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 152 22) 75 22)) (by decide +kernel)
theorem part725_ok : Verified part725 (above (below (below (below (below (below (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10) 97 9) 23 22) 8 9) 135 24) 60 22) :=
  Verified.batch (n := 204) (t := part725Word) (b := (above (below (below (below (below (below (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10) 97 9) 23 22) 8 9) 135 24) 60 22)) (by decide +kernel)
theorem part795_ok : Verified part795 (above (below (below (below (above (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23) 122 8) 93 22) 39 22) 81 22) :=
  Verified.batch (n := 200) (t := part795Word) (b := (above (below (below (below (above (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23) 122 8) 93 22) 39 22) 81 22)) (by decide +kernel)
theorem part817_ok : Verified part817 (above (below (below (below (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9) 113 22) 20 22) 39 22) :=
  Verified.batch (n := 186) (t := part817Word) (b := (above (below (below (below (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9) 113 22) 20 22) 39 22)) (by decide +kernel)
theorem part696_ok : Verified part696 (above (below (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8) 104 8) :=
  Verified.batch (n := 185) (t := part696Word) (b := (above (below (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8) 104 8)) (by decide +kernel)
theorem part175_ok : Verified part175 (above (below (below (below (below (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23) 149 22) 147 23) 4 23) 3 23) :=
  Verified.batch (n := 180) (t := part175Word) (b := (above (below (below (below (below (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23) 149 22) 147 23) 4 23) 3 23)) (by decide +kernel)
theorem part826_ok : Verified part826 (above (below (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 20 22) :=
  Verified.batch (n := 176) (t := part826Word) (b := (above (below (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 20 22)) (by decide +kernel)
theorem part531_ok : Verified part531 (above (below (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 4 22) :=
  Verified.batch (n := 175) (t := part531Word) (b := (above (below (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 4 22)) (by decide +kernel)
theorem part570_ok : Verified part570 (above (above full 143 22) 118 12) :=
  Verified.batch (n := 175) (t := part570Word) (b := (above (above full 143 22) 118 12)) (by decide +kernel)
theorem part662_ok : Verified part662 (above full 103 9) :=
  Verified.batch (n := 169) (t := part662Word) (b := (above full 103 9)) (by decide +kernel)
theorem part16_ok : Verified part16 (above (below (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9) 33 8) :=
  Verified.batch (n := 167) (t := part16Word) (b := (above (below (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9) 33 8)) (by decide +kernel)
theorem part732_ok : Verified part732 (above (below (below full 112 11) 69 11) 104 10) :=
  Verified.batch (n := 164) (t := part732Word) (b := (above (below (below full 112 11) 69 11) 104 10)) (by decide +kernel)
theorem part15_ok : Verified part15 (above (below (below (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9) 33 8) 59 8) :=
  Verified.batch (n := 161) (t := part15Word) (b := (above (below (below (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9) 33 8) 59 8)) (by decide +kernel)
theorem part824_ok : Verified part824 (above (below (below (below (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 20 22) 62 22) 6 9) :=
  Verified.batch (n := 160) (t := part824Word) (b := (above (below (below (below (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 20 22) 62 22) 6 9)) (by decide +kernel)
theorem part840_ok : Verified part840 (above (below (below (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9) 4 22) 20 22) :=
  Verified.batch (n := 160) (t := part840Word) (b := (above (below (below (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9) 4 22) 20 22)) (by decide +kernel)
theorem part470_ok : Verified part470 (above (below full 103 10) 94 9) :=
  Verified.batch (n := 154) (t := part470Word) (b := (above (below full 103 10) 94 9)) (by decide +kernel)
theorem part411_ok : Verified part411 (above (below full 129 9) 123 10) :=
  Verified.batch (n := 154) (t := part411Word) (b := (above (below full 129 9) 123 10)) (by decide +kernel)
theorem part21_ok : Verified part21 (above (below (below full 112 12) 138 11) 8 9) :=
  Verified.batch (n := 154) (t := part21Word) (b := (above (below (below full 112 12) 138 11) 8 9)) (by decide +kernel)
theorem part892_ok : Verified part892 (above (below (below (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23) 117 23) 123 22) :=
  Verified.batch (n := 152) (t := part892Word) (b := (above (below (below (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23) 117 23) 123 22)) (by decide +kernel)
theorem part302_ok : Verified part302 (above (below (below full 121 22) 88 9) 148 9) :=
  Verified.batch (n := 152) (t := part302Word) (b := (above (below (below full 121 22) 88 9) 148 9)) (by decide +kernel)
theorem part782_ok : Verified part782 (above (below (below (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22) 93 23) 6 8) 81 22) :=
  Verified.batch (n := 150) (t := part782Word) (b := (above (below (below (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22) 93 23) 6 8) 81 22)) (by decide +kernel)
theorem part781_ok : Verified part781 (above (below (below (below (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22) 93 23) 6 8) 81 22) 1 22) :=
  Verified.batch (n := 147) (t := part781Word) (b := (above (below (below (below (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22) 93 23) 6 8) 81 22) 1 22)) (by decide +kernel)
theorem part52_ok : Verified part52 (above (below full 131 17) 29 10) :=
  Verified.batch (n := 142) (t := part52Word) (b := (above (below full 131 17) 29 10)) (by decide +kernel)

end
end Thomson18.Strong
