import T18.OrderedEastB12_7Part00

namespace Thomson18.Ordered.ExactEast
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

def included : List Regrid.Key := [B17_0.key, B12_3.key, B12_7.key]
theorem verified : Regrid.Verified included := (Regrid.cons B17_0.closed (Regrid.cons B12_3.closed (Regrid.cons B12_7.closed (show Regrid.Verified [] from fun _ h => nomatch h))))
#print axioms verified

end
end Thomson18.Ordered.ExactEast
