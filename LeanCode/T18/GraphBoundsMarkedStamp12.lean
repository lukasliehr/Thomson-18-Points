import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataE

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx12 : ℤ := closed_int% (Frozen.num (box 12 12 false 16) (Swap.on (endpoint 12) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx12 : Frozen.num (box 12 12 false 16) (Swap.on (endpoint 12) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx12 := by decide +kernel
theorem cachedx12 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 12) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx12 := proofx12

noncomputable def chunky12 : ℤ := closed_int% (Frozen.num (box 12 12 false 16) (Swap.on (endpoint 12) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy12 : Frozen.num (box 12 12 false 16) (Swap.on (endpoint 12) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky12 := by decide +kernel
theorem cachedy12 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 12) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky12 := proofy12

noncomputable def chunkz12 : ℤ := closed_int% (Frozen.num (box 12 12 false 16) (Swap.on (endpoint 12) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz12 : Frozen.num (box 12 12 false 16) (Swap.on (endpoint 12) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz12 := by decide +kernel
theorem cachedz12 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 12) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz12 := proofz12

noncomputable def chunkr12 : ℤ := closed_int% (Frozen.num (box 12 12 false 16) (extRe (endpoint 12) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr12 : Frozen.num (box 12 12 false 16) (extRe (endpoint 12) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr12 := by decide +kernel
theorem cachedr12 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 12) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr12 := proofr12

noncomputable def chunks12 : ℤ := closed_int% (Frozen.num (box 12 12 false 16) (extRe (endpoint 12) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs12 : Frozen.num (box 12 12 false 16) (extRe (endpoint 12) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks12 := by decide +kernel
theorem cacheds12 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 12) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks12 := proofs12

noncomputable def chunki12 : ℤ := closed_int% (Frozen.num (box 12 12 false 16) (extIm (endpoint 12) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofi12 : Frozen.num (box 12 12 false 16) (extIm (endpoint 12) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki12 := by decide +kernel
theorem cachedi12 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 12) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki12 := proofi12

noncomputable def chunkj12 : ℤ := closed_int% (Frozen.num (box 12 12 false 16) (extIm (endpoint 12) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofj12 : Frozen.num (box 12 12 false 16) (extIm (endpoint 12) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj12 := by decide +kernel
theorem cachedj12 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 12) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj12 := proofj12

#print axioms cachedx12
end Thomson18.Marked.Special.Exterior
