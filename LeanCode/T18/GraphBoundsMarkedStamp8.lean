import T18.GraphBoundsMarkedWeights
import T18.GraphBoundsMarkedDataD

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Crossing Box12
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def chunkx8 : ℤ := closed_int% (Frozen.num (box 8 8 false 16) (Swap.on (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofx8 : Frozen.num (box 8 8 false 16) (Swap.on (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx8 := by decide +kernel
theorem cachedx8 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkx8 := proofx8

noncomputable def chunky8 : ℤ := closed_int% (Frozen.num (box 8 8 false 16) (Swap.on (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofy8 : Frozen.num (box 8 8 false 16) (Swap.on (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky8 := by decide +kernel
theorem cachedy8 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunky8 := proofy8

noncomputable def chunkz8 : ℤ := closed_int% (Frozen.num (box 8 8 false 16) (Swap.on (endpoint 8) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem proofz8 : Frozen.num (box 8 8 false 16) (Swap.on (endpoint 8) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz8 := by decide +kernel
theorem cachedz8 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (Swap.on (endpoint 8) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = chunkz8 := proofz8

noncomputable def chunkr8 : ℤ := closed_int% (Frozen.num (box 8 8 false 16) (extRe (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofr8 : Frozen.num (box 8 8 false 16) (extRe (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr8 := by decide +kernel
theorem cachedr8 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunkr8 := proofr8

noncomputable def chunks8 : ℤ := closed_int% (Frozen.num (box 8 8 false 16) (extRe (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofs8 : Frozen.num (box 8 8 false 16) (extRe (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks8 := by decide +kernel
theorem cacheds8 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extRe (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunks8 := proofs8

noncomputable def chunki8 : ℤ := closed_int% (Frozen.num (box 8 8 false 16) (extIm (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem proofi8 : Frozen.num (box 8 8 false 16) (extIm (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki8 := by decide +kernel
theorem cachedi8 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = chunki8 := proofi8

noncomputable def chunkj8 : ℤ := closed_int% (Frozen.num (box 8 8 false 16) (extIm (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem proofj8 : Frozen.num (box 8 8 false 16) (extIm (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj8 := by decide +kernel
theorem cachedj8 (a b : Fin 19) (v : Bool) :
    Frozen.num (box a b v 16) (extIm (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = chunkj8 := proofj8

#print axioms cachedx8
end Thomson18.Marked.Special.Exterior
