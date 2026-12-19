import T18.OrderedPrimeB17_1Part04

namespace Thomson18.Ordered.ExactPrime
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

def included : List Regrid.Key := [B17_1.key]
theorem verified : Regrid.Verified included := (Regrid.cons B17_1.closed (show Regrid.Verified [] from fun _ h => nomatch h))
#print axioms verified

end
end Thomson18.Ordered.ExactPrime
