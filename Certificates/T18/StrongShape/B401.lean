import T18.StrongShape.B398

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5142 leaf positions. -/
theorem part301_ok : Verified part301 (above (below (below (below full 121 22) 88 9) 148 9) 151 8) :=
  Verified.batch (n := 868) (t := part301Word) (b := (above (below (below (below full 121 22) 88 9) 148 9) 151 8)) (by decide +kernel)
theorem part191_ok : Verified part191 (above (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) :=
  Verified.batch (n := 862) (t := part191Word) (b := (above (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22)) (by decide +kernel)
theorem part874_ok : Verified part874 (above (below (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 69 8) :=
  Verified.batch (n := 858) (t := part874Word) (b := (above (below (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 69 8)) (by decide +kernel)
theorem part254_ok : Verified part254 (above (below (below (above (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 143 23) 138 22) 33 22) :=
  Verified.batch (n := 856) (t := part254Word) (b := (above (below (below (above (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 143 23) 138 22) 33 22)) (by decide +kernel)
theorem part105_ok : Verified part105 (above (below (below (below (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23) 1 22) 17 23) 82 8) :=
  Verified.batch (n := 851) (t := part105Word) (b := (above (below (below (below (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23) 1 22) 17 23) 82 8)) (by decide +kernel)
theorem part697_ok : Verified part697 (above (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8) :=
  Verified.batch (n := 847) (t := part697Word) (b := (above (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8)) (by decide +kernel)

end
end Thomson18.Strong
