import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataD

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx9 : ℤ := closed_int% (Frozen.num (box 9 9 false 16) (Swap.on (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx9 : Frozen.num (box 9 9 false 16) (Swap.on (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx9 := by decide +kernel
theorem cachedx9 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx9 := proofx9

noncomputable def chunky9 : ℤ := closed_int% (Frozen.num (box 9 9 false 16) (Swap.on (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy9 : Frozen.num (box 9 9 false 16) (Swap.on (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky9 := by decide +kernel
theorem cachedy9 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky9 := proofy9

noncomputable def chunkz9 : ℤ := closed_int% (Frozen.num (box 9 9 false 16) (Swap.on (endpoint 9) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz9 : Frozen.num (box 9 9 false 16) (Swap.on (endpoint 9) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz9 := by decide +kernel
theorem cachedz9 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 9) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz9 := proofz9

noncomputable def chunkr9 : ℤ := closed_int% (Frozen.num (box 9 9 false 16) (extRe (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr9 : Frozen.num (box 9 9 false 16) (extRe (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr9 := by decide +kernel
theorem cachedr9 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr9 := proofr9

noncomputable def chunks9 : ℤ := closed_int% (Frozen.num (box 9 9 false 16) (extRe (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs9 : Frozen.num (box 9 9 false 16) (extRe (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks9 := by decide +kernel
theorem cacheds9 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks9 := proofs9

noncomputable def chunki9 : ℤ := closed_int% (Frozen.num (box 9 9 false 16) (extIm (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofi9 : Frozen.num (box 9 9 false 16) (extIm (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki9 := by decide +kernel
theorem cachedi9 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki9 := proofi9

noncomputable def chunkj9 : ℤ := closed_int% (Frozen.num (box 9 9 false 16) (extIm (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofj9 : Frozen.num (box 9 9 false 16) (extIm (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj9 := by decide +kernel
theorem cachedj9 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj9 := proofj9

#print axioms cachedx9
end Thomson18.Marked.Special.Exterior
