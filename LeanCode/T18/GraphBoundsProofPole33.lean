import T18.GraphBoundsPoleAssembly
import T18.GraphBoundsGramPole33

noncomputable section
namespace Thomson18.Crossing.Bern.Pole33
open CAP.Bernstein Star.Code Separation.Poly
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def coeff := program false 1 2 3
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

theorem checked : Star.Good false 1 2 3 :=
  certified (d:=false) (i:=1) (j:=2) (k:=3) (by decide : 0 < scale) identity cone_ok sign

#print axioms checked
end Thomson18.Crossing.Bern.Pole33
