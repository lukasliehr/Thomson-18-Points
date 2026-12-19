import T18.PriceKernel
import T18.Penalty
import T18.GlobalProjection

/-! Sign certificates for all the univariate histogram entries. -/
noncomputable section
namespace Thomson18.Prices
open CAP.UniPos CAP.Enum Finset

def shift (i : ℕ) (t : ℝ) : ℝ :=
  2 * ((t+1)*1000 - left i) / width i - 1

def Inside (i : ℕ) (t : ℝ) : Prop :=
  (loN i : ℝ) ≤ (t+1)*1000*loD i ∧ (t+1)*1000 ≤ (hiN i : ℝ)

theorem width_pos (i : ℕ) : (0 : ℝ) < width i := by
  unfold width; split <;> norm_num

theorem loD_pos (i : ℕ) : (0 : ℝ) < loD i := by
  unfold loD; split <;> positivity

private theorem dyadic_lower {x a b n d l : ℝ} (hb : 0 < b) (hd : 0 < d)
    (h : l*b*d + 2^65*a*d ≤ 2^65*n) (hx : n ≤ x*d) :
    (l-2^64)/2^64 ≤ 2*(x-a)/b-1 :=
  have h₁ : l*b + 2^65*a ≤ 2^65*x :=
    le_of_mul_le_mul_right (by linarith only [h,hx] : (l*b+2^65*a)*d ≤ 2^65*x*d) hd
  (le_sub_iff_add_le.mpr ((le_div_iff₀ hb).mpr (by linarith only [h₁])))

private theorem dyadic_upper {x a b n r : ℝ} (hb : 0 < b)
    (h : 2^65*n ≤ r*b + 2^65*a) (hx : x ≤ n) :
    2*(x-a)/b-1 ≤ (r-2^64)/2^64 :=
  sub_le_iff_le_add.mpr ((div_le_iff₀ hb).mpr (by linarith only [h,hx]))

theorem on_interval {w : Witness} {i : ℕ} (h : stretch i w = true)
    {t : ℝ} (ht : Inside i t) :
    ((w.start : ℝ) - params.off) / 2^params.s ≤ shift i t ∧
    shift i t ≤ ((lastCut w.start w.cuts : ℝ) - params.off) / 2^params.s :=
  have hs := Bool.and_eq_true_iff.mp h
  have h1 : (w.start : ℝ)*width i*loD i + 2^65*left i*loD i ≤ 2^65*(loN i:ℝ) :=
    by exact_mod_cast Nat.ble_eq.mp hs.1
  have h2 : 2^65*(hiN i:ℝ) ≤ (lastCut w.start w.cuts : ℝ)*width i + 2^65*left i :=
    by exact_mod_cast Nat.ble_eq.mp hs.2
  ⟨by simpa only [shift, params, Nat.cast_pow, Nat.cast_ofNat] using
      dyadic_lower (width_pos i) (loD_pos i) h1 ht.1,
   by simpa only [shift, params, Nat.cast_pow, Nat.cast_ofNat] using
      dyadic_upper (width_pos i) h2 ht.2⟩

def shareSum (c : Column) (i : ℕ) (x : ℝ) :=
  let s := selected c i
  (m0 i:ℝ)*pEvalG params s.zero x + (m1 i:ℝ)*pEvalG params s.one x +
    (common i:ℝ)*pEvalG params s.two x

theorem difference {c : Column} {w : Witness} {i : ℕ} (hc : entries c i w = true)
    (x : ℝ) : pEvalG params w.poly x =
      -shareSum c i x + ((c.loss:ℝ) - weight c i) :=
  have step : ∀ j ∈ range (params.n + 1),
      (coefZG params w.poly j : ℝ)*x^j =
        -((m0 i:ℝ) * ((coefZG params (selected c i).zero j:ℝ)*x^j) +
          (m1 i:ℝ) * ((coefZG params (selected c i).one j:ℝ)*x^j) +
          (common i:ℝ) * ((coefZG params (selected c i).two j:ℝ)*x^j)) +
          (if j = 0 then (c.loss:ℝ) - weight c i else 0) :=
    fun j hj =>
      have e : coefZG params w.poly j =
          coeff i (selected c i) j + (if j = 0 then c.loss - weight c i else 0) :=
        eq_of_beq ((allBelow_iff _ _).mp hc j (mem_range.mp hj))
      by rw [e]; by_cases hz : j = 0 <;> simp [coeff, hz] <;> ring
  calc
    _ = _ := sum_congr rfl step
    _ = _ := by simp [shareSum, sum_add_distrib, sum_neg_distrib, ← mul_sum, pEvalG]

theorem price_le {c : Column} (hv : valid c = true)
    {i : ℕ} (hi : i < 210) (hf : feasible i = true) {t : ℝ} (ht : Inside i t) :
    (weight c i : ℝ) ≤ -shareSum c i (shift i t) + c.loss :=
  let w := c.proofs.getD i empty
  have hr : entries c i w = true ∧ stretch i w = true ∧
      checkPoly params w.poly w.start w.cuts = true := by
    simpa only [row, hf, if_true, Bool.and_eq_true_iff, w] using (allBelow_iff _ _).mp hv i hi
  let he := on_interval hr.2.1 ht
  have hz := (checkPoly_sound params w.poly w.start w.cuts hr.2.2 (shift i t) he.1 he.2).1
  by linarith only [hz,difference hr.1 (shift i t)]

end Thomson18.Prices
