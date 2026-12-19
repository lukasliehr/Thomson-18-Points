import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataB

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx0 : ℤ := closed_int% (Frozen.num (box 0 0 false 14) (Swap.on (endpoint 0) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx0 : Frozen.num (box 0 0 false 14) (Swap.on (endpoint 0) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx0 := by decide +kernel
theorem cachedx0 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 0) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx0 := proofx0

noncomputable def chunky0 : ℤ := closed_int% (Frozen.num (box 0 0 false 14) (Swap.on (endpoint 0) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy0 : Frozen.num (box 0 0 false 14) (Swap.on (endpoint 0) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky0 := by decide +kernel
theorem cachedy0 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 0) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky0 := proofy0

noncomputable def chunkz0 : ℤ := closed_int% (Frozen.num (box 0 0 false 14) (Swap.on (endpoint 0) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz0 : Frozen.num (box 0 0 false 14) (Swap.on (endpoint 0) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz0 := by decide +kernel
theorem cachedz0 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 0) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz0 := proofz0

noncomputable def chunkr0 : ℤ := closed_int% (Frozen.num (box 0 0 false 14) (extRe (endpoint 0) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr0 : Frozen.num (box 0 0 false 14) (extRe (endpoint 0) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr0 := by decide +kernel
theorem cachedr0 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 0) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr0 := proofr0

noncomputable def chunks0 : ℤ := closed_int% (Frozen.num (box 0 0 false 14) (extRe (endpoint 0) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs0 : Frozen.num (box 0 0 false 14) (extRe (endpoint 0) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks0 := by decide +kernel
theorem cacheds0 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 0) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks0 := proofs0

#print axioms cachedx0
end Thomson18.Marked.Special.Exterior
