import T18.AnchorsReflCore
import T18.AnchorsTaylor

/-! # The marked-pair test polynomial as a kernel computation: soundness

Each function of `T18/AnchorsK.lean` mirrors one real definition of
`AnchorsHomogeneous`, `AnchorsPoly` and `AnchorsTaylor` on sparse rational polynomials. -/
namespace Thomson18.Anchors.Refl
open Finset Zonal

theorem μQ_cast (n k : ℕ) : ((μQ n k : ℚ) : ℝ) = μ n k := by
  simp [μQ, μ]

theorem prodRange_cast (f : ℕ → ℚ) (g : ℕ → ℝ) (h : ∀ i, ((f i : ℚ) : ℝ) = g i) :
    ∀ n, ((prodRange f n : ℚ) : ℝ) = ∏ i ∈ range n, g i
  | 0 => by simp [prodRange]
  | n+1 => by rw [prodRange, Rat.cast_mul, prodRange_cast f g h n, h, prod_range_succ]

theorem sumQ_cast (f : ℕ → ℚ) (g : ℕ → ℝ) (h : ∀ i, ((f i : ℚ) : ℝ) = g i) :
    ∀ n, ((sumQ f n : ℚ) : ℝ) = ∑ i ∈ range n, g i
  | 0 => by simp [sumQ]
  | n+1 => by rw [sumQ, Rat.cast_add, sumQ_cast f g h n, h, sum_range_succ]

theorem coefQ_cast (n k : ℕ) : ((coefQ n k : ℚ) : ℝ) = coef n k :=
  prodRange_cast _ _ (fun j => by rw [Rat.cast_inv, μQ_cast]) k

theorem topQ_cast (n k : ℕ) : ((topQ n k : ℚ) : ℝ) = top n k :=
  prodRange_cast _ _ (fun j => by rw [Rat.cast_div, μQ_cast]; push_cast; ring) k

theorem wtFQ_cast (n k : ℕ) : ((wtFQ n k : ℚ) : ℝ) = wtF n k := by
  unfold wtFQ wtF
  split_ifs
  · simp
  · rw [Rat.cast_mul, coefQ_cast]; norm_num

theorem lift_top' (n : ℕ) (x p : ℝ) : liftedD n n x p = top n n := by
  rw [liftedD, if_neg (lt_irrefl n), if_pos rfl]

theorem lift_hi {n k : ℕ} (h : n < k) (x p : ℝ) : liftedD n k x p = 0 := by
  rw [liftedD, if_neg (by omega), if_neg (by omega)]

theorem lift_step' {n k : ℕ} (hk : k < n) (x p : ℝ) :
    liftedD n k x p =
      (2*((k:ℝ)+1)*x*liftedD n (k+1) x p - (p-x^2)*liftedD n (k+2) x p) / μ n k := by
  rw [liftedD, if_pos hk]

structure Fits (D : Data) (R : Record) : Prop where
  d : R.d = D.d
  b : R.b = D.b
  c : R.c = D.c
  h : ∀ n, R.h n = D.h n
  ws : ∀ n k, R.ws n k = D.ws n k

variable (r s t : ℝ)

theorem liftPair_sound (z p : Pol) (n : ℕ) : ∀ j, j ≤ n →
    ev (liftPair z p n j).1 r s t = liftedD n (n-j) (ev z r s t) (ev p r s t) ∧
    ev (liftPair z p n j).2 r s t = liftedD n (n-j+1) (ev z r s t) (ev p r s t)
  | 0, _ => by
    simp only [liftPair, ev_con, topQ_cast, Nat.sub_zero, lift_top', ev_nil,
      lift_hi (Nat.lt_succ_self n), and_self]
  | j+1, hj => by
    obtain ⟨h1, h2⟩ := liftPair_sound z p n j (by omega)
    have hk : n - (j+1) < n := by omega
    have e1 : n - (j+1) + 1 = n - j := by omega
    have e2 : n - (j+1) + 2 = n - j + 1 := by omega
    refine ⟨?_, ?_⟩
    · simp only [liftPair, ev_smul, ev_sub, ev_mul, h1, h2]
      rw [lift_step' hk, e1, e2, Rat.cast_inv, μQ_cast]
      push_cast
      ring
    · simp only [liftPair]
      rw [h1, e1]

theorem liftP_sound (z p : Pol) {n k : ℕ} (h : k ≤ n) :
    ev (liftP z p n k) r s t = liftedD n k (ev z r s t) (ev p r s t) := by
  have := (liftPair_sound r s t z p n (n-k) (Nat.sub_le n k)).1
  rwa [Nat.sub_sub_self h] at this

theorem cosPair_sound (a b : Pol) : ∀ n,
    ev (cosPair a b n).1 r s t = cosPoly (n+1) (ev a r s t) (ev b r s t) ∧
    ev (cosPair a b n).2 r s t = cosPoly n (ev a r s t) (ev b r s t)
  | 0 => by simp [cosPair, cosPoly, ev_con]
  | n+1 => by
    obtain ⟨h1, h2⟩ := cosPair_sound a b n
    refine ⟨?_, ?_⟩
    · simp only [cosPair, ev_sub, ev_smul, ev_mul, h1, h2, cosPoly]
      push_cast
      ring
    · simpa only [cosPair] using h1

theorem angleP_sound (u v p q : Pol) (m : ℕ) :
    ev (angleP u v p q m) r s t =
      angle m (ev u r s t) (ev v r s t) (ev p r s t) (ev q r s t) := by
  unfold angleP angle
  rw [(cosPair_sound r s t _ _ m).2]
  congr 1
  · simp only [angleW, ev_sub, ev_smul, ev_mul]
    push_cast
    ring
  · simp only [angleW, ev_mul, ev_sub]
    ring

variable {D : Data} {R : Record}

theorem termP_sound (hf : Fits D R) (u v p q : Pol) {n k : ℕ} (hk : k ≤ n+1) :
    ev (termP D u v p q n k) r s t =
      R.polyTerm n k (ev u r s t) (ev v r s t) (ev p r s t) (ev q r s t) := by
  unfold termP Record.polyTerm
  split_ifs with h1 h2
  · rw [hf.ws, h2]
    simp [ev_nil]
  · rw [ev_smul, ev_mul, liftP_sound r s t u p hk, angleP_sound, hf.ws]
    ring
  · exact ev_nil r s t

theorem linP_sound (hf : Fits D R) (u v p q : Pol) :
    ev (linP D u v p q) r s t =
      R.polyLin (ev u r s t) (ev v r s t) (ev p r s t) (ev q r s t) := by
  unfold linP Record.polyLin
  rw [ev_sumRange, hf.d]
  refine sum_congr rfl fun n _ => ?_
  rw [ev_sumRange]
  exact sum_congr rfl fun k hk =>
    termP_sound r s t hf u v p q (Nat.le_of_lt_succ (mem_range.mp hk))

theorem costTermP_sound (hf : Fits D R) (p q : Pol) (n k : ℕ) :
    ev (costTermP D p q n k) r s t = R.costTerm n k (ev p r s t) (ev q r s t) := by
  unfold costTermP Record.costTerm
  split_ifs with h1 h2
  · rw [hf.ws, h2]
    simp [ev_nil]
  · rw [ev_smul, ev_mul, ev_pow, ev_pow, hf.ws, hf.h, ← wtFQ_cast]
    push_cast
    ring
  · exact ev_nil r s t

theorem costP_sound (hf : Fits D R) (p q : Pol) :
    ev (costP D p q) r s t = R.polyCost (ev p r s t) (ev q r s t) := by
  unfold costP Record.polyCost
  have hs : (∑ n ∈ range D.d, R.h n) = ((sumQ D.h D.d : ℚ) : ℝ) :=
    (sumQ_cast D.h R.h (fun i => (hf.h i).symm) D.d).symm
  rw [ev_sub, ev_con, ev_sumRange, hf.d, hf.b, hs]
  push_cast
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [ev_sumRange]
  exact sum_congr rfl fun k _ => costTermP_sound r s t hf p q n k

theorem taylorP_sound (d a : ℚ) (τ : Pol) :
    ev (taylorP d a τ) r s t = taylor d a (ev τ r s t) := by
  simp only [taylorP, cubicP, taylor, cubic, ev_smul, ev_add, ev_mul, ev_sub, ev_con]
  push_cast
  ring

theorem uP_sound : ev uP r s t = 1 - r^2/2 := by
  simp only [uP, ev_sub, ev_con, ev_smul, ev_mul, ev_vR]
  push_cast
  ring

theorem vP_sound : ev vP r s t = 1 - s^2/2 := by
  simp only [vP, ev_sub, ev_con, ev_smul, ev_mul, ev_vS]
  push_cast
  ring

theorem argP_sound (τ : Pol) : ev (argP τ) r s t = (1 + ev τ r s t)/2 := by
  simp only [argP, ev_smul, ev_add, ev_con]
  push_cast
  ring

theorem argQ_sound (τ : Pol) : ev (argQ τ) r s t = (1 - ev τ r s t)/2 := by
  simp only [argQ, ev_smul, ev_sub, ev_con]
  push_cast
  ring

theorem argU_sound : ev argU r s t = ((1 - r^2/2) + (1 - s^2/2))/2 := by
  simp only [argU, ev_smul, ev_add, uP_sound, vP_sound]
  push_cast
  ring

theorem argV_sound : ev argV r s t = ((1 - r^2/2) - (1 - s^2/2))/2 := by
  simp only [argV, ev_smul, ev_sub, uP_sound, vP_sound]
  push_cast
  ring

theorem headP_sound (c d a : ℚ) (τ : Pol) :
    ev (headP c d a τ) r s t =
      r^3*s^3*((1 + c*(1 + ev τ r s t)) * taylor d a (ev τ r s t)) := by
  simp only [headP, ev_mul, ev_pow, ev_add, ev_smul, ev_con, ev_vR, ev_vS, taylorP_sound]
  push_cast
  ring

theorem coreWith_sound (hf : Fits D R) (τ lin : Pol) :
    ev (coreWith D τ lin) r s t =
      r^3*s^3*(R.polyCost ((1 + ev τ r s t)/2) ((1 - ev τ r s t)/2) - 120.08446745 +
        16 * ev lin r s t) +
      16*(r^2*s^3 + s^2*r^3 + R.c*(((1 - s^2/2) - ev τ r s t*(1 - r^2/2))*s^3 +
        ((1 - r^2/2) - ev τ r s t*(1 - s^2/2))*r^3)) := by
  simp only [coreWith, ev_add, ev_mul, ev_sub, ev_smul, ev_con, ev_pow, ev_vR, ev_vS,
    costP_sound r s t hf, argP_sound, argQ_sound, uP_sound, vP_sound, hf.c]
  have e : (120.08446745 : ℝ) = 12008446745/100000000 := by norm_num
  rw [e]
  push_cast
  ring

theorem layers_lin (hf : Fits D R) (τ : Pol) :
    ev (sumRange (layerP D τ) D.d) r s t =
      R.polyLin (((1 - r^2/2) + (1 - s^2/2))/2) (((1 - r^2/2) - (1 - s^2/2))/2)
        ((1 + ev τ r s t)/2) ((1 - ev τ r s t)/2) := by
  have h := linP_sound r s t hf argU argV (argP τ) (argQ τ)
  rw [argU_sound, argV_sound, argP_sound, argQ_sound] at h
  exact h

theorem rawP_sound (hf : Fits D R) (d a : ℚ) (τ : Pol) :
    ev (rawP D d a τ) r s t = R.raw d a r s (ev τ r s t) := by
  rw [rawP, ev_add, headP_sound, coreP, coreWith_sound r s t hf, layers_lin r s t hf]
  simp only [Record.raw, hf.c]
  ring

end Thomson18.Anchors.Refl
