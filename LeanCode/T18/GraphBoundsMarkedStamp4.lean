import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataC

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx4 : ℤ := closed_int% (Frozen.num (box 4 4 false 14) (Swap.on (endpoint 4) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx4 : Frozen.num (box 4 4 false 14) (Swap.on (endpoint 4) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx4 := by decide +kernel
theorem cachedx4 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 4) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx4 := proofx4

noncomputable def chunky4 : ℤ := closed_int% (Frozen.num (box 4 4 false 14) (Swap.on (endpoint 4) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy4 : Frozen.num (box 4 4 false 14) (Swap.on (endpoint 4) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky4 := by decide +kernel
theorem cachedy4 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 4) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky4 := proofy4

noncomputable def chunkz4 : ℤ := closed_int% (Frozen.num (box 4 4 false 14) (Swap.on (endpoint 4) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz4 : Frozen.num (box 4 4 false 14) (Swap.on (endpoint 4) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz4 := by decide +kernel
theorem cachedz4 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 4) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz4 := proofz4

noncomputable def chunkr4 : ℤ := closed_int% (Frozen.num (box 4 4 false 14) (extRe (endpoint 4) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr4 : Frozen.num (box 4 4 false 14) (extRe (endpoint 4) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr4 := by decide +kernel
theorem cachedr4 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 4) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr4 := proofr4

noncomputable def chunks4 : ℤ := closed_int% (Frozen.num (box 4 4 false 14) (extRe (endpoint 4) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs4 : Frozen.num (box 4 4 false 14) (extRe (endpoint 4) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks4 := by decide +kernel
theorem cacheds4 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 4) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks4 := proofs4

#print axioms cachedx4
end Thomson18.Marked.Special.Exterior
