import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataB

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx1 : ℤ := closed_int% (Frozen.num (box 1 1 false 14) (Swap.on (endpoint 1) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx1 : Frozen.num (box 1 1 false 14) (Swap.on (endpoint 1) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx1 := by decide +kernel
theorem cachedx1 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 1) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx1 := proofx1

noncomputable def chunky1 : ℤ := closed_int% (Frozen.num (box 1 1 false 14) (Swap.on (endpoint 1) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy1 : Frozen.num (box 1 1 false 14) (Swap.on (endpoint 1) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky1 := by decide +kernel
theorem cachedy1 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 1) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky1 := proofy1

noncomputable def chunkz1 : ℤ := closed_int% (Frozen.num (box 1 1 false 14) (Swap.on (endpoint 1) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz1 : Frozen.num (box 1 1 false 14) (Swap.on (endpoint 1) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz1 := by decide +kernel
theorem cachedz1 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 1) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz1 := proofz1

noncomputable def chunkr1 : ℤ := closed_int% (Frozen.num (box 1 1 false 14) (extRe (endpoint 1) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr1 : Frozen.num (box 1 1 false 14) (extRe (endpoint 1) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr1 := by decide +kernel
theorem cachedr1 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 1) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr1 := proofr1

noncomputable def chunks1 : ℤ := closed_int% (Frozen.num (box 1 1 false 14) (extRe (endpoint 1) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs1 : Frozen.num (box 1 1 false 14) (extRe (endpoint 1) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks1 := by decide +kernel
theorem cacheds1 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 1) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks1 := proofs1

#print axioms cachedx1
end Thomson18.Marked.Special.Exterior
