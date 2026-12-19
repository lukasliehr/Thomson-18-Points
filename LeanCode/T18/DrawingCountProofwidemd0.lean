import T18.DrawingCountFour
import T18.DrawingCountCode
import T18.GraphBoundsBernCountwidemd0
import T18.GraphBoundsBernBox

namespace Thomson18.Crossing.Bern.Countwidemd0

set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem cone_ok : ConeOK box negDet scale ⟨-1000,370⟩ ⟨-1000,370⟩ ⟨-1000,370⟩ := by
  unfold ConeOK
  decide +kernel

theorem gram_valid : GramValid box slack ⟨-1000,370⟩ ⟨-1000,370⟩ ⟨-1000,370⟩ :=
  Sign.on_gram sign cone_ok

end Thomson18.Crossing.Bern.Countwidemd0

noncomputable section
namespace Thomson18.Crossing.Bern.Countwidemd0
open CAP.Bernstein Thomson18.DrawingCounts.Triple.Trial.Code Separation.Poly
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def coeff := program .widemd false false false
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

theorem checked : Thomson18.DrawingCounts.Triple.Trial.test .widemd false false false :=
  certified (r:=.widemd) (a:=false) (b:=false) (c:=false) (by decide : 0 < scale) identity cone_ok sign

#print axioms checked
end Thomson18.Crossing.Bern.Countwidemd0
