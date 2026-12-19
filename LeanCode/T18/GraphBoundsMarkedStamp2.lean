import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataB

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx2 : ℤ := closed_int% (Frozen.num (box 2 2 false 14) (Swap.on (endpoint 2) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx2 : Frozen.num (box 2 2 false 14) (Swap.on (endpoint 2) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx2 := by decide +kernel
theorem cachedx2 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 2) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx2 := proofx2

noncomputable def chunky2 : ℤ := closed_int% (Frozen.num (box 2 2 false 14) (Swap.on (endpoint 2) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy2 : Frozen.num (box 2 2 false 14) (Swap.on (endpoint 2) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky2 := by decide +kernel
theorem cachedy2 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 2) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky2 := proofy2

noncomputable def chunkz2 : ℤ := closed_int% (Frozen.num (box 2 2 false 14) (Swap.on (endpoint 2) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz2 : Frozen.num (box 2 2 false 14) (Swap.on (endpoint 2) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz2 := by decide +kernel
theorem cachedz2 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (Swap.on (endpoint 2) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz2 := proofz2

noncomputable def chunkr2 : ℤ := closed_int% (Frozen.num (box 2 2 false 14) (extRe (endpoint 2) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr2 : Frozen.num (box 2 2 false 14) (extRe (endpoint 2) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr2 := by decide +kernel
theorem cachedr2 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 2) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr2 := proofr2

noncomputable def chunks2 : ℤ := closed_int% (Frozen.num (box 2 2 false 14) (extRe (endpoint 2) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs2 : Frozen.num (box 2 2 false 14) (extRe (endpoint 2) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks2 := by decide +kernel
theorem cacheds2 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 14) (extRe (endpoint 2) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks2 := proofs2

#print axioms cachedx2
end Thomson18.Marked.Special.Exterior
