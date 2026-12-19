import T18.MarkedBoxCode

/-! Exact one-variable identities on the diagonal. Signed rational
circuits reduce to a pair of natural polynomials. A coefficient bound
at one and one Kronecker substitution force equality of polynomials,
irrespective of the degree. -/
namespace Thomson18.Marked.Box12.Uni
open CAP CAP.UniPos Polynomial Thomson18.Crossing Thomson18.Crossing.Separation.Poly
noncomputable section
set_option maxHeartbeats 650000

def same (W : ℕ) (a b : R) : Bool :=
  let e := (a-b).num
  let m := e.unsigned (fun _ => (1:ℕ))
  let w := e.unsigned (fun _ => (1 <<< W : ℕ))
  Nat.beq w.1 w.2 && Nat.blt (Nat.add m.1 m.2) ((1 <<< W : ℕ))

theorem unique (W : ℕ) (p q : ℕ[X])
    (hp : p.eval (2^W) = q.eval (2^W)) (hb : p.eval 1 + q.eval 1 < 2^W) :
    p = q := by
  ext i
  let k := i + p.natDegree + q.natDegree + 1
  rw [eval_two_pow W k p (by unfold k; omega),eval_two_pow W k q (by unfold k; omega)] at hp
  refine packSum_injective _ _ _ _ ?_ ?_ hp i (by unfold k; omega)
  · exact fun j _ => lt_of_le_of_lt (coeff_le_eval_one p j)
      (lt_of_le_of_lt (Nat.le_add_right _ _) hb)
  · exact fun j _ => lt_of_le_of_lt (coeff_le_eval_one q j)
      (lt_of_le_of_lt (Nat.le_add_left _ _) hb)

theorem univar (e : Expr) (a : ℕ) :
    e.unsigned (fun _ => a) =
      ((e.unsigned (fun _ => (X : ℕ[X]))).1.eval a,
       (e.unsigned (fun _ => (X : ℕ[X]))).2.eval a) := by
  have h := Expr.map_unsigned (evalRingHom a) (fun _ => (X : ℕ[X])) e
  rw [show (⇑(evalRingHom a) ∘ fun _ : Fin 3 => (X : ℕ[X])) = (fun _ => a)
    from funext (fun i => eval_X (x := a))] at h
  exact h

theorem same_sound {W : ℕ} {a b : R} (h : same W a b = true) (t : ℝ) :
    a.val t t t = b.val t t t := by
  let e := (a-b).num
  let f := fun _ : Fin 3 => (X : ℕ[X])
  simp only [same,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,Nat.add_eq,
    Nat.one_shiftLeft,univar] at h
  have hq : (e.unsigned f).1 = (e.unsigned f).2 := unique W _ _ h.1 h.2
  have he := Expr.map_unsigned (rv t) f e
  rw [show (⇑(rv t) ∘ f) = ![t,t,t] from by
     funext i
     fin_cases i <;> exact rv_X t, hq] at he
  apply sub_eq_zero.mp
  rw [← R.val_sub,R.val,Expr.value]
  change ((e.unsigned ![t,t,t]).1 - (e.unsigned ![t,t,t]).2) / _ = 0
  rw [he,sub_self,zero_div]

structure ProofData where
  n : ℕ
  w : ℕ
  v : ℕ
  s : ℕ
  d : ℕ
  data : ℕ
  cuts : List ℕ

def ProofData.cfg (p : ProofData) : PParams := ⟨p.n,p.w,p.w,p.v,p.s,0,0⟩
def ProofData.poly (p : ProofData) (u : R) :=
  R.divide (R.sum (fun j => R.int (coefZG p.cfg p.data j) * u^j) (p.n+1)) p.d

theorem poly_val (p : ProofData) (hd : 0 < p.d) (u : R) (x y z : ℝ) :
    (p.poly u).val x y z = pEvalG p.cfg p.data (u.val x y z) / p.d := by
  simp only [ProofData.poly,R.val_div _ _ hd,R.val_sum,R.val_mul,R.val_int,R.val_pow,pEvalG]
  rfl

def verified (W : ℕ) (a : R) (p : ProofData) : Bool :=
  Nat.blt 0 p.d && Nat.beq (lastCut 0 p.cuts) (2^p.s) &&
    checkPoly p.cfg p.data 0 p.cuts && same W a (p.poly (R.onevar 0))

theorem verified_sound {W : ℕ} {a : R} {p : ProofData} (h : verified W a p = true)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : 0 ≤ a.val t t t := by
  simp only [verified,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
  rw [same_sound h.2 t,poly_val p h.1.1.1,R.val_var]
  change 0 ≤ pEvalG p.cfg p.data t / p.d
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact (checkPoly_sound p.cfg p.data 0 p.cuts h.1.2 t
    (by simpa [ProofData.cfg] using ht)
    (by simpa [ProofData.cfg,h.1.1.2] using hu)).1

#print axioms verified_sound
end
end Thomson18.Marked.Box12.Uni

