import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataD

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx10 : ℤ := closed_int% (Frozen.num (box 10 10 false 16) (Swap.on (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx10 : Frozen.num (box 10 10 false 16) (Swap.on (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx10 := by decide +kernel
theorem cachedx10 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx10 := proofx10

noncomputable def chunky10 : ℤ := closed_int% (Frozen.num (box 10 10 false 16) (Swap.on (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy10 : Frozen.num (box 10 10 false 16) (Swap.on (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky10 := by decide +kernel
theorem cachedy10 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky10 := proofy10

noncomputable def chunkz10 : ℤ := closed_int% (Frozen.num (box 10 10 false 16) (Swap.on (endpoint 10) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz10 : Frozen.num (box 10 10 false 16) (Swap.on (endpoint 10) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz10 := by decide +kernel
theorem cachedz10 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 10) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz10 := proofz10

noncomputable def chunkr10 : ℤ := closed_int% (Frozen.num (box 10 10 false 16) (extRe (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr10 : Frozen.num (box 10 10 false 16) (extRe (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr10 := by decide +kernel
theorem cachedr10 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr10 := proofr10

noncomputable def chunks10 : ℤ := closed_int% (Frozen.num (box 10 10 false 16) (extRe (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs10 : Frozen.num (box 10 10 false 16) (extRe (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks10 := by decide +kernel
theorem cacheds10 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks10 := proofs10

noncomputable def chunki10 : ℤ := closed_int% (Frozen.num (box 10 10 false 16) (extIm (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofi10 : Frozen.num (box 10 10 false 16) (extIm (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki10 := by decide +kernel
theorem cachedi10 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki10 := proofi10

noncomputable def chunkj10 : ℤ := closed_int% (Frozen.num (box 10 10 false 16) (extIm (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofj10 : Frozen.num (box 10 10 false 16) (extIm (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj10 := by decide +kernel
theorem cachedj10 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj10 := proofj10

#print axioms cachedx10
end Thomson18.Marked.Special.Exterior
