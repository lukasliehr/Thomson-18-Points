import T18.OrderedNorthB11_7Part00

namespace Thomson18.Ordered.ExactNorth
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

def included : List Regrid.Key := [B14_0.key, B14_1.key, B11_7.key]
theorem verified : Regrid.Verified included := (Regrid.cons B14_0.closed (Regrid.cons B14_1.closed (Regrid.cons B11_7.closed (show Regrid.Verified [] from fun _ h => nomatch h))))
#print axioms verified

end
end Thomson18.Ordered.ExactNorth
