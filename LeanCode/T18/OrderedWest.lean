import T18.OrderedWestB21_2Part00

namespace Thomson18.Ordered.ExactWest
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

def included : List Regrid.Key := [B15_1.key, B16_0.key, B21_2.key]
theorem verified : Regrid.Verified included := (Regrid.cons B15_1.closed (Regrid.cons B16_0.closed (Regrid.cons B21_2.closed (show Regrid.Verified [] from fun _ h => nomatch h))))
#print axioms verified

end
end Thomson18.Ordered.ExactWest
