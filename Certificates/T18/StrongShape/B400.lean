import T18.StrongShape.B397

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5346 leaf positions. -/
theorem part95_ok : Verified part95 (above (above (below (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22) 48 23) 60 7) :=
  Verified.batch (n := 906) (t := part95Word) (b := (above (above (below (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22) 48 23) 60 7)) (by decide +kernel)
theorem part467_ok : Verified part467 (above (below (below (below (below full 103 10) 94 9) 135 23) 133 9) 9 8) :=
  Verified.batch (n := 893) (t := part467Word) (b := (above (below (below (below (below full 103 10) 94 9) 135 23) 133 9) 9 8)) (by decide +kernel)
theorem part64_ok : Verified part64 (above (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) :=
  Verified.batch (n := 893) (t := part64Word) (b := (above (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8)) (by decide +kernel)
theorem part390_ok : Verified part390 (above (above (below (below (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23) 69 22) 82 23) 68 22) :=
  Verified.batch (n := 892) (t := part390Word) (b := (above (above (below (below (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23) 69 22) 82 23) 68 22)) (by decide +kernel)
theorem part188_ok : Verified part188 (above (below (above (below (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22) 48 23) 60 8) 152 23) :=
  Verified.batch (n := 887) (t := part188Word) (b := (above (below (above (below (below (below (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) 143 22) 1 22) 48 23) 60 8) 152 23)) (by decide +kernel)
theorem part67_ok : Verified part67 (above (above (below (below (above (below (below (below full 138 22) 117 13) 39 23) 4 22) 37 23) 59 8) 81 22) 33 22) :=
  Verified.batch (n := 875) (t := part67Word) (b := (above (above (below (below (above (below (below (below full 138 22) 117 13) 39 23) 4 22) 37 23) 59 8) 81 22) 33 22)) (by decide +kernel)

end
end Thomson18.Strong
