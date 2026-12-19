import T18.OrderedUpperCases03

namespace Thomson18.Ordered.ExactUpper
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

def included : List Regrid.Key := [B6_0.key, B6_15.key, B6_6.key, B6_1.key, B11_1.key, B10_0.key, B10_6.key, B11_11.key, B10_5.key, B10_12.key, B11_3.key, B10_13.key, B10_8.key, B10_4.key, B11_9.key, B11_4.key]
theorem verified : Regrid.Verified included := (Regrid.cons B6_0.closed (Regrid.cons B6_15.closed (Regrid.cons B6_6.closed (Regrid.cons B6_1.closed (Regrid.cons B11_1.closed (Regrid.cons B10_0.closed (Regrid.cons B10_6.closed (Regrid.cons B11_11.closed (Regrid.cons B10_5.closed (Regrid.cons B10_12.closed (Regrid.cons B11_3.closed (Regrid.cons B10_13.closed (Regrid.cons B10_8.closed (Regrid.cons B10_4.closed (Regrid.cons B11_9.closed (Regrid.cons B11_4.closed (show Regrid.Verified [] from fun _ h => nomatch h)))))))))))))))))
#print axioms verified

end
end Thomson18.Ordered.ExactUpper
