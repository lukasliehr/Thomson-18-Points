import T18.MarkedBoxCode
import T18.MarkedCellSound
import T18.MarkedBox12

/-! Exact connection of the rational circuits to the source endpoint.
In particular the constant includes the full Legendre diagonal. -/
namespace Thomson18.Marked.Box12.Code
open Finset CAP.Wsos Thomson18.Crossing
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

theorem total_val (f : ℕ → R) (n : ℕ) (x y z : ℝ) :
    (R.sum f n).val x y z = ∑ i : Fin n, (f i).val x y z := by
  rw [R.val_sum,← Fin.sum_univ_eq_sum_range]

theorem coeff_eq (D : Endpoint) (k i j : ℕ) :
    coeff D k i j = CAP.PSD.dataEntry (params k) (raw D k).1 i j :=
  congrArg (fun v : ℕ => (v:ℤ)-2^50) (Cell.digit_eq D k i j)

theorem entry_val (r : Fin 19) (k : Fin 13) (i j : Ix k) (x y z : ℝ) :
    (entry (endpoint r) k i j).val x y z = block r k i j := by
  have hg : gram (endpoint r) k i j = CAP.PSD.gram (params k) (raw (endpoint r) k).1 i j := by
    simp only [gram,← Fin.ext_iff,← Fin.lt_def,coeff_eq]
    rfl
  rw [entry,hg,R.val_div _ _ (by decide : 0 < 2^53),R.val_int,Nat.cast_pow,Nat.cast_ofNat]
  simp [block,Matrix.smul_apply,div_eq_mul_inv,mul_comm]

theorem cheb_val (u : R) (x y z : ℝ) : ∀ n,
    (cheb u n).val x y z = tV (u.val x y z) n
  | 0 => by simp [cheb,tV]
  | 1 => by simp [cheb,tV]
  | n+2 => by rw [cheb,R.val_sub,R.val_mul,R.val_mul,R.val_nat,Nat.cast_ofNat,
      cheb_val u x y z (n+1),cheb_val u x y z n,tV]

theorem circle_val (u v t : R) (x y z : ℝ) : ∀ n,
    (circle u v t n).val x y z = Zonal.Q n (u.val x y z) (v.val x y z) (t.val x y z)
  | 0 => by simp [circle,Zonal.Q]
  | 1 => by simp [circle,Zonal.Q]
  | n+2 => by simp only [circle,Zonal.Q_step,R.val_sub,R.val_mul,R.val_nat,Nat.cast_ofNat,
      Nat.cast_one,R.val_pow,circle_val u v t x y z n,circle_val u v t x y z (n+1)]

theorem legP_val (u : R) (x y z : ℝ) : ∀ n, (legP u n).val x y z = Zonal.P n (u.val x y z)
  | 0 => by simp [legP,Zonal.P_zero]
  | 1 => by simp [legP,Zonal.P_first]
  | n+2 => by
    rw [legP,R.val_div _ _ (by omega)]
    simp only [R.val_sub,R.val_mul,R.val_nat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_one,legP_val u x y z (n+1),legP_val u x y z n,← Zonal.legendre_rec]
    exact mul_div_cancel_left₀ _ (show (n:ℝ) + 2 ≠ 0 by positivity)

theorem variableU_val (u : R) (x y z : ℝ) :
    (variableU u).val x y z = argument (u.val x y z) := by
  simp only [variableU,R.val_div _ _ (by decide : 0 < 218),R.val_add,R.val_mul,
    R.val_nat,Nat.cast_ofNat,argument]

theorem vec_val (k : Fin 13) (u : R) (i : Ix k) (x y z : ℝ) :
    (vec k u i).val x y z = basis k (u.val x y z) i := by
  unfold vec basis
  split
  · rw [cheb_val,variableU_val]
  · simp

theorem form_val (r : Fin 19) (k : Fin 13) (u v : R) (x y z : ℝ) :
    (form (endpoint r) k u v).val x y z =
    bil r k (basis k (u.val x y z)) (basis k (v.val x y z)) := by
  simp only [form,total_val,R.val_mul,entry_val,vec_val,bil,mul_sum]

theorem root_val (r : Fin 19) (u v w : R) (x y z : ℝ) :
    (root (endpoint r) u v w).val x y z =
      ∑ k, kernels r k (u.val x y z) (v.val x y z) (w.val x y z) := by
  simp only [root,total_val,R.val_mul,form_val,circle_val,kernels]

theorem dyad_val (a : ℤ) (x y z : ℝ) :
    (dyad a).val x y z = (a:ℝ)/2^52 := by
  rw [dyad,R.val_div _ _ (by decide : 0 < 2^52),R.val_int,Nat.cast_pow,Nat.cast_ofNat]

theorem leg_val (r : Fin 19) (i : Fin 12) (x y z : ℝ) :
    (leg (endpoint r) i).val x y z = ell r i := by
  rw [leg,R.val_div _ _ (by decide : 0 < 2^52),R.val_nat,Nat.cast_pow,Nat.cast_ofNat,ell]

theorem legPoly_val (r : Fin 19) (u : R) (x y z : ℝ) :
    (legPoly (endpoint r) u).val x y z = legVal r (u.val x y z) := by
  simp only [legPoly,total_val,R.val_mul,leg_val,legP_val,legVal]

theorem fPoly_val (r : Fin 19) (u : R) (x y z : ℝ) :
    (fPoly (endpoint r) u).val x y z = F r (u.val x y z) := by
  simp only [fPoly,total_val,R.val_mul,force,dyad_val,cheb_val,variableU_val,F]

theorem absF_val (r : Fin 19) (x y z : ℝ) :
    (absF (endpoint r)).val x y z = B r := by
  rw [absF,total_val]
  simp [dyad_val,B,abs_div]

theorem sigma_val (r : Fin 19) (u : R) (x y z : ℝ) :
    (sigma (endpoint r) u).val x y z =
      legVal r (u.val x y z) + diag r (u.val x y z) := by
  simp only [sigma,R.val_add,legPoly_val,root_val,R.val_nat,Nat.cast_one,kernels,
    Zonal.Q_diag,diag]

theorem fixed_val (r : Fin 19) (x y z : ℝ) :
    (fixed (endpoint r)).val x y z = b₀ r + τ r + 18 * legVal r 1/816 := by
  simp only [fixed,R.val_add,R.val_div _ _ (by decide : 0 < 816),R.val_mul,R.val_nat,
    R.val_div _ _ (by decide : 0 < 2^52),dyad_val,total_val,leg_val,legVal,Zonal.P_one,
    mul_one,Nat.cast_pow,Nat.cast_ofNat,b₀,τ]

def Mixed (r : Fin 19) (x y z : ℝ) :=
  -(2*((∑ k, kernels r k x y z)+(∑ k, kernels r k x z y)+(∑ k, kernels r k y z x))) -
  (b₀ r + τ r + 18 * legVal r 1/816)

theorem mixed_val (r : Fin 19) (x y z : ℝ) :
    (mixed (endpoint r)).val x y z = Mixed r x y z := by
  simp only [mixed,R.val_sub,R.val_neg,R.val_mul,R.val_add,R.val_nat,Nat.cast_ofNat,
    root_val,fixed_val,R.val_var,Mixed]
  rfl

theorem mixed_repr (r : Fin 19) {P : CAP.Bernstein.Params} {d data : ℕ}
    (hd : 0 < d) (h : (mixed (endpoint r)).agreesR P data d = true) (x y z : ℝ) :
    Mixed r x y z = CAP.Bernstein.pEval P data x y z / (d:ℝ) :=
  (mixed_val r x y z).symm.trans (R.agreesR_sound hd h x y z)

#print axioms mixed_repr
end
end Thomson18.Marked.Box12.Code
