import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataF

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx16 : ℤ := closed_int% (Frozen.num (box 16 16 false 16) (Swap.on (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx16 : Frozen.num (box 16 16 false 16) (Swap.on (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx16 := by decide +kernel
theorem cachedx16 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx16 := proofx16

noncomputable def chunky16 : ℤ := closed_int% (Frozen.num (box 16 16 false 16) (Swap.on (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy16 : Frozen.num (box 16 16 false 16) (Swap.on (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky16 := by decide +kernel
theorem cachedy16 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky16 := proofy16

noncomputable def chunkz16 : ℤ := closed_int% (Frozen.num (box 16 16 false 16) (Swap.on (endpoint 16) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz16 : Frozen.num (box 16 16 false 16) (Swap.on (endpoint 16) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz16 := by decide +kernel
theorem cachedz16 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 16) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz16 := proofz16

noncomputable def chunkr16 : ℤ := closed_int% (Frozen.num (box 16 16 false 16) (extRe (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr16 : Frozen.num (box 16 16 false 16) (extRe (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr16 := by decide +kernel
theorem cachedr16 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr16 := proofr16

noncomputable def chunks16 : ℤ := closed_int% (Frozen.num (box 16 16 false 16) (extRe (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs16 : Frozen.num (box 16 16 false 16) (extRe (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks16 := by decide +kernel
theorem cacheds16 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks16 := proofs16

noncomputable def chunki16 : ℤ := closed_int% (Frozen.num (box 16 16 false 16) (extIm (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofi16 : Frozen.num (box 16 16 false 16) (extIm (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki16 := by decide +kernel
theorem cachedi16 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki16 := proofi16

noncomputable def chunkj16 : ℤ := closed_int% (Frozen.num (box 16 16 false 16) (extIm (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofj16 : Frozen.num (box 16 16 false 16) (extIm (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj16 := by decide +kernel
theorem cachedj16 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj16 := proofj16

#print axioms cachedx16
end Thomson18.Marked.Special.Exterior
