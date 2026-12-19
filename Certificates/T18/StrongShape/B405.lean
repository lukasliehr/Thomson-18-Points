import T18.StrongShape.B402

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5277 leaf positions. -/
theorem part842_ok : Verified part842 (above (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9) :=
  Verified.batch (n := 768) (t := part842Word) (b := (above (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9)) (by decide +kernel)
theorem part784_ok : Verified part784 (above (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22) 93 23) :=
  Verified.batch (n := 765) (t := part784Word) (b := (above (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22) 93 23)) (by decide +kernel)
theorem part177_ok : Verified part177 (above (below (below (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23) 149 22) 147 23) :=
  Verified.batch (n := 762) (t := part177Word) (b := (above (below (below (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23) 149 22) 147 23)) (by decide +kernel)
theorem part367_ok : Verified part367 (below (below (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22) 105 22) :=
  Verified.batch (n := 749) (t := part367Word) (b := (below (below (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22) 105 22)) (by decide +kernel)
theorem part138_ok : Verified part138 (above (below (below (below (below (below (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23) 1 22) 17 23) 137 22) 105 9) 149 22) :=
  Verified.batch (n := 749) (t := part138Word) (b := (above (below (below (below (below (below (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23) 1 22) 17 23) 137 22) 105 9) 149 22)) (by decide +kernel)
theorem part748_ok : Verified part748 (above (below (above (below (below (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 1 23) 133 23) 142 8) 152 23) :=
  Verified.batch (n := 748) (t := part748Word) (b := (above (below (above (below (below (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 1 23) 133 23) 142 8) 152 23)) (by decide +kernel)
theorem part484_ok : Verified part484 (above (below (below (above (below (below (below (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 146 23) 152 22) 17 23) 142 23) 81 22) 149 22) :=
  Verified.batch (n := 736) (t := part484Word) (b := (above (below (below (above (below (below (below (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 146 23) 152 22) 17 23) 142 23) 81 22) 149 22)) (by decide +kernel)

end
end Thomson18.Strong
