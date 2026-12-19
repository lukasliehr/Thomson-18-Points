import T18.StrongShape.B377

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5385 leaf positions. -/
theorem part313_ok : Verified part313 (above (below (below (below full 123 17) 123 9) 62 22) 129 9) :=
  Verified.batch (n := 1357) (t := part313Word) (b := (above (below (below (below full 123 17) 123 9) 62 22) 129 9)) (by decide +kernel)
theorem part911_ok : Verified part911 (above (above (above (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 4 22) :=
  Verified.batch (n := 1351) (t := part911Word) (b := (above (above (above (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 4 22)) (by decide +kernel)
theorem part115_ok : Verified part115 (above (below (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22) 152 23) :=
  Verified.batch (n := 1351) (t := part115Word) (b := (above (below (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22) 152 23)) (by decide +kernel)
theorem part310_ok : Verified part310 (above (above (below (below (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22) 138 22) 20 22) 136 23) :=
  Verified.batch (n := 1326) (t := part310Word) (b := (above (above (below (below (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22) 138 22) 20 22) 136 23)) (by decide +kernel)

end
end Thomson18.Strong
