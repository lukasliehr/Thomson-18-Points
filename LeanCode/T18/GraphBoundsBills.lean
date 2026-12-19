import T18.GraphBoundsBillS
import T18.GraphBoundsBillD
import T18.GraphBoundsBillX
import T18.GraphBoundsBillY
noncomputable section
namespace Thomson18.Crossing.Price
open Finset CAP.Wsos CAP.UniPos
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem all_radial : ∀ k : Kind, OnClass k
  | .side => BillS.verified
  | .diagonal => BillD.verified
  | .inter => BillX.verified
  | .ordinary => BillY.verified

theorem radial_checked : RadialTests :=
  fun i j _ t ht => by simpa only [bill_eq] using all_radial (kind i j) t ht

#print axioms radial_checked

end Thomson18.Crossing.Price
