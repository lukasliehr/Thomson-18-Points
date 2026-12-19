import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataF

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx17 : ℤ := closed_int% (Frozen.num (box 17 17 false 16) (Swap.on (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx17 : Frozen.num (box 17 17 false 16) (Swap.on (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx17 := by decide +kernel
theorem cachedx17 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx17 := proofx17

noncomputable def chunky17 : ℤ := closed_int% (Frozen.num (box 17 17 false 16) (Swap.on (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy17 : Frozen.num (box 17 17 false 16) (Swap.on (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky17 := by decide +kernel
theorem cachedy17 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky17 := proofy17

noncomputable def chunkz17 : ℤ := closed_int% (Frozen.num (box 17 17 false 16) (Swap.on (endpoint 17) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz17 : Frozen.num (box 17 17 false 16) (Swap.on (endpoint 17) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz17 := by decide +kernel
theorem cachedz17 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 17) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz17 := proofz17

noncomputable def chunkr17 : ℤ := closed_int% (Frozen.num (box 17 17 false 16) (extRe (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr17 : Frozen.num (box 17 17 false 16) (extRe (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr17 := by decide +kernel
theorem cachedr17 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr17 := proofr17

noncomputable def chunks17 : ℤ := closed_int% (Frozen.num (box 17 17 false 16) (extRe (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs17 : Frozen.num (box 17 17 false 16) (extRe (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks17 := by decide +kernel
theorem cacheds17 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks17 := proofs17

noncomputable def chunki17 : ℤ := closed_int% (Frozen.num (box 17 17 false 16) (extIm (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofi17 : Frozen.num (box 17 17 false 16) (extIm (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki17 := by decide +kernel
theorem cachedi17 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki17 := proofi17

noncomputable def chunkj17 : ℤ := closed_int% (Frozen.num (box 17 17 false 16) (extIm (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofj17 : Frozen.num (box 17 17 false 16) (extIm (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj17 := by decide +kernel
theorem cachedj17 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj17 := proofj17

#print axioms cachedx17
end Thomson18.Marked.Special.Exterior
