import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataA

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx7 : ℤ := closed_int% (Frozen.num (box 7 7 false 14) (Swap.on (endpoint 7) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx7 : Frozen.num (box 7 7 false 14) (Swap.on (endpoint 7) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx7 := by decide +kernel
theorem cachedx7 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 7) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx7 := proofx7

noncomputable def chunky7 : ℤ := closed_int% (Frozen.num (box 7 7 false 14) (Swap.on (endpoint 7) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy7 : Frozen.num (box 7 7 false 14) (Swap.on (endpoint 7) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky7 := by decide +kernel
theorem cachedy7 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 7) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky7 := proofy7

noncomputable def chunkz7 : ℤ := closed_int% (Frozen.num (box 7 7 false 14) (Swap.on (endpoint 7) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz7 : Frozen.num (box 7 7 false 14) (Swap.on (endpoint 7) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz7 := by decide +kernel
theorem cachedz7 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 7) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz7 := proofz7

noncomputable def chunkr7 : ℤ := closed_int% (Frozen.num (box 7 7 false 14) (extRe (endpoint 7) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr7 : Frozen.num (box 7 7 false 14) (extRe (endpoint 7) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr7 := by decide +kernel
theorem cachedr7 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 7) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr7 := proofr7

noncomputable def chunks7 : ℤ := closed_int% (Frozen.num (box 7 7 false 14) (extRe (endpoint 7) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs7 : Frozen.num (box 7 7 false 14) (extRe (endpoint 7) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks7 := by decide +kernel
theorem cacheds7 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 7) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks7 := proofs7

#print axioms cachedx7
end Thomson18.Marked.Special.Exterior
