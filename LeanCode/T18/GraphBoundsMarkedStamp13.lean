import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataE

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx13 : ℤ := closed_int% (Frozen.num (box 13 13 false 16) (Swap.on (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx13 : Frozen.num (box 13 13 false 16) (Swap.on (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx13 := by decide +kernel
theorem cachedx13 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx13 := proofx13

noncomputable def chunky13 : ℤ := closed_int% (Frozen.num (box 13 13 false 16) (Swap.on (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy13 : Frozen.num (box 13 13 false 16) (Swap.on (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky13 := by decide +kernel
theorem cachedy13 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky13 := proofy13

noncomputable def chunkz13 : ℤ := closed_int% (Frozen.num (box 13 13 false 16) (Swap.on (endpoint 13) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz13 : Frozen.num (box 13 13 false 16) (Swap.on (endpoint 13) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz13 := by decide +kernel
theorem cachedz13 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 13) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz13 := proofz13

noncomputable def chunkr13 : ℤ := closed_int% (Frozen.num (box 13 13 false 16) (extRe (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr13 : Frozen.num (box 13 13 false 16) (extRe (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr13 := by decide +kernel
theorem cachedr13 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr13 := proofr13

noncomputable def chunks13 : ℤ := closed_int% (Frozen.num (box 13 13 false 16) (extRe (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs13 : Frozen.num (box 13 13 false 16) (extRe (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks13 := by decide +kernel
theorem cacheds13 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks13 := proofs13

noncomputable def chunki13 : ℤ := closed_int% (Frozen.num (box 13 13 false 16) (extIm (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofi13 : Frozen.num (box 13 13 false 16) (extIm (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki13 := by decide +kernel
theorem cachedi13 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki13 := proofi13

noncomputable def chunkj13 : ℤ := closed_int% (Frozen.num (box 13 13 false 16) (extIm (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofj13 : Frozen.num (box 13 13 false 16) (extIm (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj13 := by decide +kernel
theorem cachedj13 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj13 := proofj13

#print axioms cachedx13
end Thomson18.Marked.Special.Exterior
