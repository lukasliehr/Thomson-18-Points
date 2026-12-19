import T18.StrongShape.B400

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5648 leaf positions. -/
theorem part566_ok : Verified part566 (above (below full 143 22) 118 11) :=
  Verified.batch (n := 829) (t := part566Word) (b := (above (below full 143 22) 118 11)) (by decide +kernel)
theorem part462_ok : Verified part462 (above (below full 98 10) 44 9) :=
  Verified.batch (n := 820) (t := part462Word) (b := (above (below full 98 10) 44 9)) (by decide +kernel)
theorem part744_ok : Verified part744 (above (below full 123 11) 5 9) :=
  Verified.batch (n := 806) (t := part744Word) (b := (above (below full 123 11) 5 9)) (by decide +kernel)
theorem part714_ok : Verified part714 (below (above (below (below full 34 9) 7 8) 126 10) 28 9) :=
  Verified.batch (n := 805) (t := part714Word) (b := (below (above (below (below full 34 9) 7 8) 126 10) 28 9)) (by decide +kernel)
theorem part74_ok : Verified part74 (above (below (below (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 112 23) 93 22) :=
  Verified.batch (n := 801) (t := part74Word) (b := (above (below (below (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 112 23) 93 22)) (by decide +kernel)
theorem part397_ok : Verified part397 (above (below (above (above (below (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 105 22) 67 22) 87 22) 98 22) :=
  Verified.batch (n := 794) (t := part397Word) (b := (above (below (above (above (below (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 105 22) 67 22) 87 22) 98 22)) (by decide +kernel)
theorem part103_ok : Verified part103 (above (below (below (below (below (below (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23) 1 22) 17 23) 82 8) 4 22) 147 23) :=
  Verified.batch (n := 793) (t := part103Word) (b := (above (below (below (below (below (below (below (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 33 23) 1 22) 17 23) 82 8) 4 22) 147 23)) (by decide +kernel)

end
end Thomson18.Strong
