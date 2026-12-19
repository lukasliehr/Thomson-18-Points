import T18.OrderedCentralCases03

namespace Thomson18.Ordered.ExactCentral
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

def included : List Regrid.Key := [A9_5.key, B10_2.key, B12_6.key, B12_1.key, B12_4.key, B12_0.key, B12_5.key, B12_2.key, B13_5.key]
theorem verified : Regrid.Verified included := (Regrid.cons A9_5.closed (Regrid.cons B10_2.closed (Regrid.cons B12_6.closed (Regrid.cons B12_1.closed (Regrid.cons B12_4.closed (Regrid.cons B12_0.closed (Regrid.cons B12_5.closed (Regrid.cons B12_2.closed (Regrid.cons B13_5.closed (show Regrid.Verified [] from fun _ h => nomatch h))))))))))
#print axioms verified

end
end Thomson18.Ordered.ExactCentral
