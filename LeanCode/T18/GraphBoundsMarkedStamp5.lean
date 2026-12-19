import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataA

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx5 : ℤ := closed_int% (Frozen.num (box 5 5 false 14) (Swap.on (endpoint 5) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx5 : Frozen.num (box 5 5 false 14) (Swap.on (endpoint 5) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx5 := by decide +kernel
theorem cachedx5 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 5) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx5 := proofx5

noncomputable def chunky5 : ℤ := closed_int% (Frozen.num (box 5 5 false 14) (Swap.on (endpoint 5) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy5 : Frozen.num (box 5 5 false 14) (Swap.on (endpoint 5) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky5 := by decide +kernel
theorem cachedy5 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 5) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky5 := proofy5

noncomputable def chunkz5 : ℤ := closed_int% (Frozen.num (box 5 5 false 14) (Swap.on (endpoint 5) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz5 : Frozen.num (box 5 5 false 14) (Swap.on (endpoint 5) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz5 := by decide +kernel
theorem cachedz5 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 5) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz5 := proofz5

noncomputable def chunkr5 : ℤ := closed_int% (Frozen.num (box 5 5 false 14) (extRe (endpoint 5) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr5 : Frozen.num (box 5 5 false 14) (extRe (endpoint 5) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr5 := by decide +kernel
theorem cachedr5 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 5) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr5 := proofr5

noncomputable def chunks5 : ℤ := closed_int% (Frozen.num (box 5 5 false 14) (extRe (endpoint 5) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs5 : Frozen.num (box 5 5 false 14) (extRe (endpoint 5) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks5 := by decide +kernel
theorem cacheds5 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 5) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks5 := proofs5

#print axioms cachedx5
end Thomson18.Marked.Special.Exterior
