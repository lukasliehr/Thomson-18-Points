import T18.GraphBoundsRational
import CAP.UniPos.Packed
import T18.Basic

/-! A single-variable specialization of the rational expression checker.
Evaluate positive and negative parts at 1 for a bound on every coefficient,
then at a sufficiently large power of two. Equality of the packed words
implies equality of the polynomials by CAP's packing theorem. -/
noncomputable section
namespace Thomson18.Histogram.Uni
open Crossing Crossing.Separation.Poly Polynomial Finset CAP CAP.UniPos

def deg : Expr → ℕ
  | .lit _ => 0
  | .var _ => 1
  | .neg e => deg e
  | .plus e f => max (deg e) (deg f)
  | .times e f => deg e + deg f

def pol (e : Expr) : ℕ[X] × ℕ[X] := e.unsigned (fun _ => X)

theorem deg_le (e : Expr) :
    (pol e).1.natDegree ≤ deg e ∧ (pol e).2.natDegree ≤ deg e := by
  induction e with
  | lit n => simp [pol,Expr.unsigned,deg]
  | var i => simp [pol,Expr.unsigned,deg]
  | neg e ih => exact ⟨ih.2,ih.1⟩
  | plus e f he hf =>
    exact ⟨(natDegree_add_le _ _).trans (max_le_max he.1 hf.1),
      (natDegree_add_le _ _).trans (max_le_max he.2 hf.2)⟩
  | times e f he hf =>
    exact ⟨(natDegree_add_le _ _).trans (max_le
      ((natDegree_mul_le).trans (Nat.add_le_add he.1 hf.1))
      ((natDegree_mul_le).trans (Nat.add_le_add he.2 hf.2))),
      (natDegree_add_le _ _).trans (max_le
      ((natDegree_mul_le).trans (Nat.add_le_add he.1 hf.2))
      ((natDegree_mul_le).trans (Nat.add_le_add he.2 hf.1)))⟩

def plug (e : Expr) (x : ℕ) := e.unsigned (fun _ => x)

theorem plug_eval (e : Expr) (x : ℕ) :
    plug e x = ((pol e).1.eval x, (pol e).2.eval x) :=
  let h := Expr.map_unsigned (evalRingHom x) (fun _ => (X : ℕ[X])) e
  by simpa only [pol,plug,Function.comp_def,coe_evalRingHom,eval_X] using h

theorem plug_real (e : Expr) (x : ℝ) :
    e.unsigned (fun _ => x) = ((pol e).1.eval₂ (Nat.castRingHom ℝ) x,
      (pol e).2.eval₂ (Nat.castRingHom ℝ) x) :=
  let h := Expr.map_unsigned (eval₂RingHom (Nat.castRingHom ℝ) x) (fun _ => (X : ℕ[X])) e
  by simpa only [pol,Function.comp_def,coe_eval₂RingHom,eval₂_X] using h

def zeroCheck (w : ℕ) (e : Expr) : Bool :=
  let maxVal := plug e 1
  let word := plug e (Nat.shiftLeft 1 w)
  Nat.blt maxVal.1 (Nat.shiftLeft 1 w) &&
    Nat.blt maxVal.2 (Nat.shiftLeft 1 w) && Nat.beq word.1 word.2

theorem zero_poly {e : Expr} {w : ℕ} (h : zeroCheck w e = true) :
    (pol e).1 = (pol e).2 :=
  let n := deg e + 1
  let hd := deg_le e
  let hp : (pol e).1.natDegree < n := Nat.lt_succ_of_le hd.1
  let hn : (pol e).2.natDegree < n := Nat.lt_succ_of_le hd.2
  by
    simp only [zeroCheck,plug_eval,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,show Nat.shiftLeft 1 w = 2^w from Nat.one_shiftLeft w] at h
    have he := h.2
    rw [eval_two_pow w n _ hp,eval_two_pow w n _ hn] at he
    have heq := packSum_injective w n (pol e).1.coeff (pol e).2.coeff
      (fun i _ => (coeff_le_eval_one _ i).trans_lt h.1.1)
      (fun i _ => (coeff_le_eval_one _ i).trans_lt h.1.2) he
    exact Polynomial.ext fun i =>
      (lt_or_ge i n).elim (heq i) (fun h' =>
        (coeff_eq_zero_of_natDegree_lt (hp.trans_le h')).trans
          (coeff_eq_zero_of_natDegree_lt (hn.trans_le h')).symm)

theorem zero_sound {e : Expr} {w : ℕ} (h : zeroCheck w e = true) (x : ℝ) :
    e.value x x x = 0 :=
  let hv : (![x,x,x] : Fin 3 → ℝ) = fun _ => x := funext fun i => by fin_cases i <;> rfl
  by rw [Expr.value,hv,plug_real,zero_poly h,sub_self]

def same (w : ℕ) (a b : R) := zeroCheck w (a-b).num

theorem same_sound {w : ℕ} {a b : R} (h : same w a b = true) (x : ℝ) :
    a.val x x x = b.val x x x :=
  sub_eq_zero.mp ((R.val_sub a b x x x).symm.trans
    (show (a-b).val x x x = 0 by rw [R.val,zero_sound h, zero_div]))

def via (P : PParams) (data : ℕ) (u : R) : R :=
  R.sum (fun k => R.int (coefZG P data k)*u^k) (P.n+1)

theorem via_val (P : PParams) (data : ℕ) (u : R) (x : ℝ) :
    (via P data u).val x x x = pEvalG P data (u.val x x x) := by
  simp only [via,pEvalG,R.val_sum,R.val_mul,R.val_pow,R.val_int]

end Thomson18.Histogram.Uni

