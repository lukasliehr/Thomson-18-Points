import T18.DrawingCountPair
import T18.DrawingCountCode
import T18.GraphBoundsBernCounthv2
import T18.GraphBoundsBernBox

namespace Thomson18.Crossing.Bern.Counthv2

set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem cone_ok : ConeOK box negDet scale ⟨-1000,370⟩ ⟨370,744⟩ ⟨370,744⟩ := by
  unfold ConeOK
  decide +kernel

theorem gram_valid : GramValid box slack ⟨-1000,370⟩ ⟨370,744⟩ ⟨370,744⟩ :=
  Sign.on_gram sign cone_ok

end Thomson18.Crossing.Bern.Counthv2

noncomputable section
namespace Thomson18.Crossing.Bern.Counthv2
open CAP.Bernstein Thomson18.DrawingCounts.Triple.Trial.Code Separation.Poly
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def coeff := program .hv false true true
noncomputable def num := Expr.lit (stretch coeff.den scale) * coeff.num
noncomputable def den := stretch scale coeff.den

theorem okDegree : degOK (Nat.succ box.n) num = true := by decide +kernel
theorem okBudget : bitsOK box den num = true := by decide +kernel
theorem okWord : wordOK box slack den num = true := by decide +kernel

theorem identity : coeff.agreesR box slack scale = true :=
  have hd : dataOk box slack = true := by decide +kernel
  have hv : Nat.ble 1 box.V = true := by decide +kernel
  by change (((Nat.ble 1 box.V && dataOk box slack && degOK (Nat.succ box.n) num) &&
          bitsOK box den num) && wordOK box slack den num) = true
     rw [hv,hd,okDegree,okBudget,okWord]; rfl

theorem checked : Thomson18.DrawingCounts.Triple.Trial.test .hv false true true :=
  certified (r:=.hv) (a:=false) (b:=true) (c:=true) (by decide : 0 < scale) identity cone_ok sign

#print axioms checked
end Thomson18.Crossing.Bern.Counthv2
