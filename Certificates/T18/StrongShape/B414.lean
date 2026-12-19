import T18.StrongShape.B411

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5371 leaf positions. -/
theorem part282_ok : Verified part282 (above (below full 125 10) 117 10) :=
  Verified.batch (n := 471) (t := part282Word) (b := (above (below full 125 10) 117 10)) (by decide +kernel)
theorem part474_ok : Verified part474 (above (below (below (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 54 22) 75 22) :=
  Verified.batch (n := 470) (t := part474Word) (b := (above (below (below (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 54 22) 75 22)) (by decide +kernel)
theorem part487_ok : Verified part487 (above (below (below (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 146 23) 152 22) :=
  Verified.batch (n := 468) (t := part487Word) (b := (above (below (below (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 146 23) 152 22)) (by decide +kernel)
theorem part315_ok : Verified part315 (below (above (above (below (below full 123 17) 123 9) 62 22) 20 22) 67 22) :=
  Verified.batch (n := 464) (t := part315Word) (b := (below (above (above (below (below full 123 17) 123 9) 62 22) 20 22) 67 22)) (by decide +kernel)
theorem part250_ok : Verified part250 (above (below (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 33 23) :=
  Verified.batch (n := 455) (t := part250Word) (b := (above (below (below (below (below (above (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 151 23) 4 23) 17 23) 37 23) 33 23)) (by decide +kernel)
theorem part647_ok : Verified part647 (above (below (below (below full 33 10) 69 18) 138 10) 97 8) :=
  Verified.batch (n := 454) (t := part647Word) (b := (above (below (below (below full 33 10) 69 18) 138 10) 97 8)) (by decide +kernel)
theorem part848_ok : Verified part848 (above (below (below (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9) 113 23) 62 22) :=
  Verified.batch (n := 442) (t := part848Word) (b := (above (below (below (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9) 113 23) 62 22)) (by decide +kernel)
theorem part671_ok : Verified part671 (below (above (below full 122 12) 39 22) 136 22) :=
  Verified.batch (n := 439) (t := part671Word) (b := (below (above (below full 122 12) 39 22) 136 22)) (by decide +kernel)
theorem part515_ok : Verified part515 (above (below (below (above (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 146 23) 17 23) 152 22) :=
  Verified.batch (n := 434) (t := part515Word) (b := (above (below (below (above (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 146 23) 17 23) 152 22)) (by decide +kernel)
theorem part50_ok : Verified part50 (above (below (below (below full 131 17) 29 10) 6 9) 87 9) :=
  Verified.batch (n := 433) (t := part50Word) (b := (above (below (below (below full 131 17) 29 10) 6 9) 87 9)) (by decide +kernel)
theorem part555_ok : Verified part555 (above (above (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 152 22) :=
  Verified.batch (n := 422) (t := part555Word) (b := (above (above (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 152 22)) (by decide +kernel)
theorem part618_ok : Verified part618 (above (below (below full 137 13) 99 11) 17 9) :=
  Verified.batch (n := 419) (t := part618Word) (b := (above (below (below full 137 13) 99 11) 17 9)) (by decide +kernel)

end
end Thomson18.Strong
