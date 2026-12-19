import T18.StrongShape.B403

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5004 leaf positions. -/
theorem part378_ok : Verified part378 (above (above (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 143 23) :=
  Verified.batch (n := 734) (t := part378Word) (b := (above (above (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 143 23)) (by decide +kernel)
theorem part253_ok : Verified part253 (above (below (below (below (above (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 143 23) 138 22) 33 22) 1 22) :=
  Verified.batch (n := 730) (t := part253Word) (b := (above (below (below (below (above (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 143 23) 138 22) 33 22) 1 22)) (by decide +kernel)
theorem part508_ok : Verified part508 (above (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) :=
  Verified.batch (n := 722) (t := part508Word) (b := (above (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22)) (by decide +kernel)
theorem part491_ok : Verified part491 (above (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) :=
  Verified.batch (n := 708) (t := part491Word) (b := (above (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22)) (by decide +kernel)
theorem part460_ok : Verified part460 (above (above (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22) :=
  Verified.batch (n := 704) (t := part460Word) (b := (above (above (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22)) (by decide +kernel)
theorem part158_ok : Verified part158 (above (above (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 9) :=
  Verified.batch (n := 703) (t := part158Word) (b := (above (above (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 9)) (by decide +kernel)
theorem part238_ok : Verified part238 (above (above (below (below full 108 9) 131 9) 20 22) 75 22) :=
  Verified.batch (n := 703) (t := part238Word) (b := (above (above (below (below full 108 9) 131 9) 20 22) 75 22)) (by decide +kernel)

end
end Thomson18.Strong
