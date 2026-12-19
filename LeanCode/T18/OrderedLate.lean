import T18.OrderedLateCases04

namespace Thomson18.Ordered.ExactLate
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

def included : List Regrid.Key := [B15_0.key, B15_5.key, B15_2.key, B15_7.key, B15_4.key, B20_1.key, B20_5.key, B20_6.key, B20_11.key, B20_3.key, B20_4.key]
theorem verified : Regrid.Verified included := (Regrid.cons B15_0.closed (Regrid.cons B15_5.closed (Regrid.cons B15_2.closed (Regrid.cons B15_7.closed (Regrid.cons B15_4.closed (Regrid.cons B20_1.closed (Regrid.cons B20_5.closed (Regrid.cons B20_6.closed (Regrid.cons B20_11.closed (Regrid.cons B20_3.closed (Regrid.cons B20_4.closed (show Regrid.Verified [] from fun _ h => nomatch h))))))))))))
#print axioms verified

end
end Thomson18.Ordered.ExactLate
