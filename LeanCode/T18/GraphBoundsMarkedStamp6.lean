import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataA

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx6 : ℤ := closed_int% (Frozen.num (box 6 6 false 14) (Swap.on (endpoint 6) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx6 : Frozen.num (box 6 6 false 14) (Swap.on (endpoint 6) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx6 := by decide +kernel
theorem cachedx6 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 6) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx6 := proofx6

noncomputable def chunky6 : ℤ := closed_int% (Frozen.num (box 6 6 false 14) (Swap.on (endpoint 6) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy6 : Frozen.num (box 6 6 false 14) (Swap.on (endpoint 6) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky6 := by decide +kernel
theorem cachedy6 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 6) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky6 := proofy6

noncomputable def chunkz6 : ℤ := closed_int% (Frozen.num (box 6 6 false 14) (Swap.on (endpoint 6) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz6 : Frozen.num (box 6 6 false 14) (Swap.on (endpoint 6) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz6 := by decide +kernel
theorem cachedz6 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 6) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz6 := proofz6

noncomputable def chunkr6 : ℤ := closed_int% (Frozen.num (box 6 6 false 14) (extRe (endpoint 6) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr6 : Frozen.num (box 6 6 false 14) (extRe (endpoint 6) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr6 := by decide +kernel
theorem cachedr6 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 6) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr6 := proofr6

noncomputable def chunks6 : ℤ := closed_int% (Frozen.num (box 6 6 false 14) (extRe (endpoint 6) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs6 : Frozen.num (box 6 6 false 14) (extRe (endpoint 6) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks6 := by decide +kernel
theorem cacheds6 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 6) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks6 := proofs6

#print axioms cachedx6
end Thomson18.Marked.Special.Exterior
