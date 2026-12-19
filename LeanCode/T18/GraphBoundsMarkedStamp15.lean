import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataE

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx15 : ℤ := closed_int% (Frozen.num (box 15 15 false 16) (Swap.on (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx15 : Frozen.num (box 15 15 false 16) (Swap.on (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx15 := by decide +kernel
theorem cachedx15 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx15 := proofx15

noncomputable def chunky15 : ℤ := closed_int% (Frozen.num (box 15 15 false 16) (Swap.on (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy15 : Frozen.num (box 15 15 false 16) (Swap.on (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky15 := by decide +kernel
theorem cachedy15 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky15 := proofy15

noncomputable def chunkz15 : ℤ := closed_int% (Frozen.num (box 15 15 false 16) (Swap.on (endpoint 15) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz15 : Frozen.num (box 15 15 false 16) (Swap.on (endpoint 15) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz15 := by decide +kernel
theorem cachedz15 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 15) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz15 := proofz15

noncomputable def chunkr15 : ℤ := closed_int% (Frozen.num (box 15 15 false 16) (extRe (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr15 : Frozen.num (box 15 15 false 16) (extRe (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr15 := by decide +kernel
theorem cachedr15 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr15 := proofr15

noncomputable def chunks15 : ℤ := closed_int% (Frozen.num (box 15 15 false 16) (extRe (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs15 : Frozen.num (box 15 15 false 16) (extRe (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks15 := by decide +kernel
theorem cacheds15 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks15 := proofs15

noncomputable def chunki15 : ℤ := closed_int% (Frozen.num (box 15 15 false 16) (extIm (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofi15 : Frozen.num (box 15 15 false 16) (extIm (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki15 := by decide +kernel
theorem cachedi15 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki15 := proofi15

noncomputable def chunkj15 : ℤ := closed_int% (Frozen.num (box 15 15 false 16) (extIm (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofj15 : Frozen.num (box 15 15 false 16) (extIm (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj15 := by decide +kernel
theorem cachedj15 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj15 := proofj15

#print axioms cachedx15
end Thomson18.Marked.Special.Exterior
