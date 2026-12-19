import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataF

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx18 : ℤ := closed_int% (Frozen.num (box 18 18 false 16) (Swap.on (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx18 : Frozen.num (box 18 18 false 16) (Swap.on (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx18 := by decide +kernel
theorem cachedx18 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx18 := proofx18

noncomputable def chunky18 : ℤ := closed_int% (Frozen.num (box 18 18 false 16) (Swap.on (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy18 : Frozen.num (box 18 18 false 16) (Swap.on (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky18 := by decide +kernel
theorem cachedy18 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky18 := proofy18

noncomputable def chunkz18 : ℤ := closed_int% (Frozen.num (box 18 18 false 16) (Swap.on (endpoint 18) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz18 : Frozen.num (box 18 18 false 16) (Swap.on (endpoint 18) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz18 := by decide +kernel
theorem cachedz18 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 18) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz18 := proofz18

noncomputable def chunkr18 : ℤ := closed_int% (Frozen.num (box 18 18 false 16) (extRe (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr18 : Frozen.num (box 18 18 false 16) (extRe (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr18 := by decide +kernel
theorem cachedr18 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr18 := proofr18

noncomputable def chunks18 : ℤ := closed_int% (Frozen.num (box 18 18 false 16) (extRe (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs18 : Frozen.num (box 18 18 false 16) (extRe (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks18 := by decide +kernel
theorem cacheds18 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks18 := proofs18

noncomputable def chunki18 : ℤ := closed_int% (Frozen.num (box 18 18 false 16) (extIm (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofi18 : Frozen.num (box 18 18 false 16) (extIm (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki18 := by decide +kernel
theorem cachedi18 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki18 := proofi18

noncomputable def chunkj18 : ℤ := closed_int% (Frozen.num (box 18 18 false 16) (extIm (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofj18 : Frozen.num (box 18 18 false 16) (extIm (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj18 := by decide +kernel
theorem cachedj18 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj18 := proofj18

#print axioms cachedx18
end Thomson18.Marked.Special.Exterior
