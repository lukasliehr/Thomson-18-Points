import T18.AnchorsValue
import T18.AnchorsKMon

/-! # Soundness of the kernel polynomial arithmetic of `T18/AnchorsK.lean`

A polynomial is a list of terms. Every operation is proved sound for the real
evaluation `ev`, with no assumption on the order of the lists. Sorted inputs
only make the kernel evaluation combine equal monomials. -/
namespace Thomson18.Anchors.Refl
open Finset

noncomputable def Tm.ev (a : Tm) (r s t : ℝ) : ℝ := (a.c : ℝ) * r^a.i * s^a.j * t^a.k

noncomputable def ev (p : Pol) (r s t : ℝ) : ℝ := (p.map fun a => a.ev r s t).sum

variable (r s t : ℝ)

theorem ev_nil : ev [] r s t = 0 := by simp [ev]
theorem ev_cons (a : Tm) (p : Pol) : ev (a :: p) r s t = a.ev r s t + ev p r s t := by
  simp [ev]

theorem same_ev {x y : Tm} (h : x.same y = true) :
    Tm.ev ⟨x.i, x.j, x.k, x.c + y.c⟩ r s t = x.ev r s t + y.ev r s t := by
  simp only [Tm.same, Bool.and_eq_true] at h
  obtain ⟨hi, hj, hk⟩ := h
  have hi := Nat.eq_of_beq_eq_true hi
  have hj := Nat.eq_of_beq_eq_true hj
  have hk := Nat.eq_of_beq_eq_true hk
  simp only [Tm.ev, ← hi, ← hj, ← hk, Rat.cast_add]
  ring

theorem ev_mergeAux (x : Tm) (rest : Pol → Pol) (E : ℝ)
    (h : ∀ q, ev (rest q) r s t = E + ev q r s t) :
    ∀ q, ev (mergeAux x rest q) r s t = x.ev r s t + E + ev q r s t
  | [] => by simp only [mergeAux, ev_cons, h, ev_nil]; ring
  | y :: ys => by
    rw [mergeAux]
    cases hs : x.same y with
    | true =>
      simp only [cond_true, ev_cons, h, same_ev r s t hs]
      ring
    | false =>
      cases hb : x.before y with
      | true =>
        simp only [cond_false, cond_true, ev_cons, h]
        ring
      | false =>
        simp only [cond_false, ev_cons, ev_mergeAux x rest E h ys]
        ring

theorem ev_add : ∀ p q : Pol, ev (add p q) r s t = ev p r s t + ev q r s t
  | [], q => by simp [add, ev_nil]
  | x :: xs, q => by
    rw [add, ev_mergeAux r s t x (add xs) (ev xs r s t) (fun q => ev_add xs q), ev_cons]

theorem ev_smul (q : ℚ) (p : Pol) : ev (smul q p) r s t = q * ev p r s t := by
  induction p with
  | nil => simp [smul, ev]
  | cons a p ih =>
    simp only [smul, List.map_cons, ev_cons] at ih ⊢
    rw [ih]
    simp only [Tm.ev, Rat.cast_mul]
    ring

theorem ev_mulTm (x : Tm) (p : Pol) : ev (mulTm x p) r s t = x.ev r s t * ev p r s t := by
  induction p with
  | nil => simp [mulTm, ev]
  | cons a p ih =>
    simp only [mulTm, List.map_cons, ev_cons] at ih ⊢
    rw [ih]
    simp only [Tm.ev, Rat.cast_mul, Nat.add_eq, pow_add]
    ring

theorem ev_mul : ∀ p q : Pol, ev (mul p q) r s t = ev p r s t * ev q r s t
  | [], q => by simp [mul, ev_nil]
  | x :: xs, q => by
    rw [mul, ev_add, ev_mulTm, ev_mul xs q, ev_cons]
    ring

theorem ev_sub (p q : Pol) : ev (sub p q) r s t = ev p r s t - ev q r s t := by
  rw [sub, ev_add, ev_smul]
  push_cast
  ring

theorem ev_con (q : ℚ) : ev (con q) r s t = q := by simp [con, ev, Tm.ev]
theorem ev_vR : ev vR r s t = r := by simp [vR, ev, Tm.ev]
theorem ev_vS : ev vS r s t = s := by simp [vS, ev, Tm.ev]
theorem ev_vT : ev vT r s t = t := by simp [vT, ev, Tm.ev]

theorem ev_pow (p : Pol) : ∀ n, ev (pow p n) r s t = ev p r s t ^ n
  | 0 => by simp [pow, ev_con]
  | n+1 => by rw [pow, ev_mul, ev_pow p n, pow_succ']

theorem ev_sumRange (f : ℕ → Pol) : ∀ n,
    ev (sumRange f n) r s t = ∑ i ∈ range n, ev (f i) r s t
  | 0 => by simp [sumRange, ev_nil]
  | n+1 => by rw [sumRange, ev_add, ev_sumRange f n, sum_range_succ]

theorem ev_isZero {p : Pol} (h : isZero p = true) : ev p r s t = 0 := by
  induction p with
  | nil => exact ev_nil r s t
  | cons a p ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h ih
    rw [ev_cons, ih h.2, Tm.ev, h.1]
    simp

theorem ev_nonneg {p : Pol} (h : nonneg p = true) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ ev p r s t := by
  induction p with
  | nil => exact (ev_nil r s t).ge
  | cons a p ih =>
    simp only [nonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h ih
    rw [ev_cons]
    have hc : (0:ℝ) ≤ a.c := by exact_mod_cast h.1
    exact add_nonneg (by unfold Tm.ev; positivity) (ih h.2)

theorem ev_ofMons (l : List Mon) : ev (ofMons l) r s t = value l r s t := by
  induction l with
  | nil => simp [ofMons, ev, value]
  | cons a l ih =>
    simp only [ofMons, List.map_cons, ev_cons, value, List.sum_cons] at ih ⊢
    rw [ih]
    simp [Tm.ev, oneTerm]

/-! ## Sorting -/

theorem ev_mergePairs : ∀ l : List Pol, ev (sumList (mergePairs l)) r s t = ev (sumList l) r s t
  | [] => by rw [mergePairs]
  | [a] => by rw [mergePairs]
  | a :: b :: rest => by
    rw [mergePairs]
    simp only [sumList, ev_add, ev_mergePairs rest]
    ring

theorem ev_mergeAll : ∀ (n : ℕ) (l : List Pol), ev (mergeAll n l) r s t = ev (sumList l) r s t
  | 0, l => by rw [mergeAll]
  | n+1, l => by rw [mergeAll, ev_mergeAll n, ev_mergePairs]

theorem ev_singletons : ∀ p : Pol, ev (sumList (p.map fun a => [a])) r s t = ev p r s t
  | [] => by rw [List.map_nil, sumList]
  | a :: p => by
    rw [List.map_cons, sumList, ev_add, ev_singletons p, ev_cons, ev_cons, ev_nil, add_zero]

theorem ev_sortPol (p : Pol) : ev (sortPol p) r s t = ev p r s t := by
  rw [sortPol, ev_mergeAll, ev_singletons]

theorem ev_sortMons (l : List Mon) : ev (sortMons l) r s t = value l r s t := by
  rw [sortMons, ev_sortPol, ev_ofMons]

end Thomson18.Anchors.Refl
