import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataC

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx3 : ℤ := closed_int% (Frozen.num (box 3 3 false 14) (Swap.on (endpoint 3) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx3 : Frozen.num (box 3 3 false 14) (Swap.on (endpoint 3) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx3 := by decide +kernel
theorem cachedx3 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 3) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx3 := proofx3

noncomputable def chunky3 : ℤ := closed_int% (Frozen.num (box 3 3 false 14) (Swap.on (endpoint 3) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy3 : Frozen.num (box 3 3 false 14) (Swap.on (endpoint 3) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky3 := by decide +kernel
theorem cachedy3 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 3) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky3 := proofy3

noncomputable def chunkz3 : ℤ := closed_int% (Frozen.num (box 3 3 false 14) (Swap.on (endpoint 3) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz3 : Frozen.num (box 3 3 false 14) (Swap.on (endpoint 3) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz3 := by decide +kernel
theorem cachedz3 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 3) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz3 := proofz3

noncomputable def chunkr3 : ℤ := closed_int% (Frozen.num (box 3 3 false 14) (extRe (endpoint 3) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr3 : Frozen.num (box 3 3 false 14) (extRe (endpoint 3) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr3 := by decide +kernel
theorem cachedr3 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 3) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr3 := proofr3

noncomputable def chunks3 : ℤ := closed_int% (Frozen.num (box 3 3 false 14) (extRe (endpoint 3) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs3 : Frozen.num (box 3 3 false 14) (extRe (endpoint 3) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks3 := by decide +kernel
theorem cacheds3 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 3) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks3 := proofs3

#print axioms cachedx3
end Thomson18.Marked.Special.Exterior
