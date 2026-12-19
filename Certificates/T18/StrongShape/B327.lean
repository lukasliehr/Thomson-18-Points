import T18.StrongShape.B324

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4644 leaf positions. -/
theorem part415_ok : Verified part415 (below (below (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) :=
  Verified.batch (n := 2326) (t := part415Word) (b := (below (below (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23)) (by decide +kernel)
theorem part145_ok : Verified part145 (above (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) :=
  Verified.batch (n := 2318) (t := part145Word) (b := (above (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23)) (by decide +kernel)

end
end Thomson18.Strong
