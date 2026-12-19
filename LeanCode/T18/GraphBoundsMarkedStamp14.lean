import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataE

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx14 : ℤ := closed_int% (Frozen.num (box 14 14 false 16) (Swap.on (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx14 : Frozen.num (box 14 14 false 16) (Swap.on (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx14 := by decide +kernel
theorem cachedx14 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx14 := proofx14

noncomputable def chunky14 : ℤ := closed_int% (Frozen.num (box 14 14 false 16) (Swap.on (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy14 : Frozen.num (box 14 14 false 16) (Swap.on (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky14 := by decide +kernel
theorem cachedy14 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky14 := proofy14

noncomputable def chunkz14 : ℤ := closed_int% (Frozen.num (box 14 14 false 16) (Swap.on (endpoint 14) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz14 : Frozen.num (box 14 14 false 16) (Swap.on (endpoint 14) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz14 := by decide +kernel
theorem cachedz14 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 14) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz14 := proofz14

noncomputable def chunkr14 : ℤ := closed_int% (Frozen.num (box 14 14 false 16) (extRe (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr14 : Frozen.num (box 14 14 false 16) (extRe (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr14 := by decide +kernel
theorem cachedr14 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr14 := proofr14

noncomputable def chunks14 : ℤ := closed_int% (Frozen.num (box 14 14 false 16) (extRe (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs14 : Frozen.num (box 14 14 false 16) (extRe (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks14 := by decide +kernel
theorem cacheds14 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks14 := proofs14

noncomputable def chunki14 : ℤ := closed_int% (Frozen.num (box 14 14 false 16) (extIm (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofi14 : Frozen.num (box 14 14 false 16) (extIm (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki14 := by decide +kernel
theorem cachedi14 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki14 := proofi14

noncomputable def chunkj14 : ℤ := closed_int% (Frozen.num (box 14 14 false 16) (extIm (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofj14 : Frozen.num (box 14 14 false 16) (extIm (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj14 := by decide +kernel
theorem cachedj14 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj14 := proofj14

#print axioms cachedx14
end Thomson18.Marked.Special.Exterior
