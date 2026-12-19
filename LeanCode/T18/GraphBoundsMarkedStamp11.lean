import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataD

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx11 : ℤ := closed_int% (Frozen.num (box 11 11 false 16) (Swap.on (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx11 : Frozen.num (box 11 11 false 16) (Swap.on (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx11 := by decide +kernel
theorem cachedx11 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx11 := proofx11

noncomputable def chunky11 : ℤ := closed_int% (Frozen.num (box 11 11 false 16) (Swap.on (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy11 : Frozen.num (box 11 11 false 16) (Swap.on (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky11 := by decide +kernel
theorem cachedy11 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky11 := proofy11

noncomputable def chunkz11 : ℤ := closed_int% (Frozen.num (box 11 11 false 16) (Swap.on (endpoint 11) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz11 : Frozen.num (box 11 11 false 16) (Swap.on (endpoint 11) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz11 := by decide +kernel
theorem cachedz11 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 11) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz11 := proofz11

noncomputable def chunkr11 : ℤ := closed_int% (Frozen.num (box 11 11 false 16) (extRe (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr11 : Frozen.num (box 11 11 false 16) (extRe (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr11 := by decide +kernel
theorem cachedr11 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr11 := proofr11

noncomputable def chunks11 : ℤ := closed_int% (Frozen.num (box 11 11 false 16) (extRe (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs11 : Frozen.num (box 11 11 false 16) (extRe (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks11 := by decide +kernel
theorem cacheds11 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks11 := proofs11

noncomputable def chunki11 : ℤ := closed_int% (Frozen.num (box 11 11 false 16) (extIm (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofi11 : Frozen.num (box 11 11 false 16) (extIm (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki11 := by decide +kernel
theorem cachedi11 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki11 := proofi11

noncomputable def chunkj11 : ℤ := closed_int% (Frozen.num (box 11 11 false 16) (extIm (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofj11 : Frozen.num (box 11 11 false 16) (extIm (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj11 := by decide +kernel
theorem cachedj11 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj11 := proofj11

#print axioms cachedx11
end Thomson18.Marked.Special.Exterior
