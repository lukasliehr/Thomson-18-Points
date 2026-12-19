import T18.StrongShape.B407

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5443 leaf positions. -/
theorem part393_ok : Verified part393 (below (below (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 105 22) :=
  Verified.batch (n := 615) (t := part393Word) (b := (below (below (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 105 22)) (by decide +kernel)
theorem part825_ok : Verified part825 (above (below (below (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 20 22) 62 22) :=
  Verified.batch (n := 612) (t := part825Word) (b := (above (below (below (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 20 22) 62 22)) (by decide +kernel)
theorem part599_ok : Verified part599 (above (below (below full 20 12) 135 22) 131 22) :=
  Verified.batch (n := 612) (t := part599Word) (b := (above (below (below full 20 12) 135 22) 131 22)) (by decide +kernel)
theorem part227_ok : Verified part227 (above (above (below (below (below (below full 108 9) 131 9) 20 22) 75 22) 117 22) 87 23) :=
  Verified.batch (n := 609) (t := part227Word) (b := (above (above (below (below (below (below full 108 9) 131 9) 20 22) 75 22) 117 22) 87 23)) (by decide +kernel)
theorem part328_ok : Verified part328 (above (below (below full 87 11) 115 10) 136 9) :=
  Verified.batch (n := 607) (t := part328Word) (b := (above (below (below full 87 11) 115 10) 136 9)) (by decide +kernel)
theorem part318_ok : Verified part318 (above (above (above (above (below (below full 123 17) 123 9) 62 22) 20 22) 67 22) 129 9) :=
  Verified.batch (n := 604) (t := part318Word) (b := (above (above (above (above (below (below full 123 17) 123 9) 62 22) 20 22) 67 22) 129 9)) (by decide +kernel)
theorem part445_ok : Verified part445 (above (below (below (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23) 136 23) 152 22) :=
  Verified.batch (n := 597) (t := part445Word) (b := (above (below (below (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23) 136 23) 152 22)) (by decide +kernel)
theorem part382_ok : Verified part382 (above (below (above (below (above (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 0 22) 82 22) 22 22) 98 22) :=
  Verified.batch (n := 596) (t := part382Word) (b := (above (below (above (below (above (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 0 22) 82 22) 22 22) 98 22)) (by decide +kernel)
theorem part189_ok : Verified part189 (above (above (below (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22) 48 23) 60 8) :=
  Verified.batch (n := 591) (t := part189Word) (b := (above (above (below (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22) 48 23) 60 8)) (by decide +kernel)

end
end Thomson18.Strong
