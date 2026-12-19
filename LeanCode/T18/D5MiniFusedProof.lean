import T18.D5MiniFusedLinear
import T18.D5MiniDiag
import T18.D5MiniPositiveProof

/-! The fused numerical comparison is equal to the signed price check
for every input, including words which fail the fast path guard. -/
noncomputable section
namespace Thomson18.Whole.Factor.Direct.Mini.Fused
open CAP CAP.Enum Queue FamilyArithmetic
open FactorReplay (force G)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 100000

theorem trace_eq (a b c d e : ℕ) : trace a b c d e = Kron.traces a b c d e :=
  congrArg (fun D : ℕ → ℕ => FactorReplay.S6 (D a) (D b) (D c) (D d) (D e) 0)
    (funext FactorReplay.diagSum_eq)

private theorem compare_bill (p : ℕ → Bool) (q : ℕ → ℕ → Bool)
    (t u x y : ℕ) (z : Bool) (ht : t = u) (hx : x = y) :
    (frcN t fun v => cond (p v) (frcN x fun w => q w v) z) =
    (if p u then frcN y fun w => q w u else z) := by
  rw [force,Bool.cond_eq_ite,ht,hx]

theorem body_eq (T H a b c d e : ℕ) :
    body table T H a b c d e = Positive.body T H a b c d e :=
  compare_bill
    (fun t => Trace.small t && (FactorFast.posOK a && (FactorFast.posOK b &&
      (FactorFast.posOK c && (FactorFast.posOK d && FactorFast.posOK e)))))
    (fun z t => FactorReplay.totalOK z (Nat.add t 309237645312))
    (trace a b c d e) (Kron.traces a b c d e) (table T H a b c d e)
    (FactorFast.addUp 153 (Positive.price T H a b c d e))
    (Positive.bill plain T H a b c d e) (trace_eq a b c d e) (table_eq T H a b c d e)

theorem cost_eq (T H n : ℕ) : cost table T H n = Positive.test T H n :=
  (Kron.force_body (body table T H) (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)).trans
    ((body_eq T H (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)).trans
      (Kron.force_body (Positive.body T H) (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)).symm)

theorem run_eq : run = Positive.run :=
  congrArg execute (funext fun T => funext fun H => funext fun n => cost_eq T H n)

theorem valid_positive {b : Block} {xs : List ℕ} (v : Valid b xs) : Positive.Valid b xs :=
  (congrArg (fun f : Block → ℕ → Bool => allList (f b) xs) run_eq).symm.trans v

theorem finish {b : Block} {xs : List ℕ} (v : Valid b xs) (h : covers b xs = true) :
    Checked b := Positive.finish (valid_positive v) h

#print axioms fast_eq
#print axioms table_eq
#print axioms run_eq
#print axioms finish
end Thomson18.Whole.Factor.Direct.Mini.Fused
