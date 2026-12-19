import T18.MarkedInteger

/-! Connection between the row checker and a point in a closed marked leaf. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section


theorem slope_interval (r : Fin 19) :
    d₀ r ≤ 1 / rad (t₀ r) ∧ 1 / rad (t₀ r) < d₀ r + 1/10^15 :=
  let d := endpoint r
  let k := d.knot.natAbs
  let h₀ : k < 100 := (metadata_spec r).2.1
  let h₁ : d.slope^2*(10000-k*k) ≤ 10^34 := (metadata_spec r).2.2.1
  let h₂ : 10^34 < (d.slope+1)^2*(10000-k*k) := (metadata_spec r).2.2.2.1
  let m : ℕ := 10000-k*k
  let h₃ : (m:ℝ) = 10000 - (d.knot:ℝ)^2 := by
    rw [show m = 10000-k*k from rfl, Nat.cast_sub (by nlinarith only [h₀]),
      Nat.cast_ofNat, Nat.cast_mul,← sq, show (k:ℝ) = |(d.knot:ℝ)| by simp [k],sq_abs]
  let h₄ : (d.slope:ℝ)^2 * m ≤ 10^34 := by exact_mod_cast h₁
  let h₅ : (10:ℝ)^34 < ((d.slope:ℝ)+1)^2 * m := by exact_mod_cast h₂
  let ht := knot_bounds r
  let hp : 0 < rad (t₀ r) := Real.sqrt_pos.mpr (by nlinarith [ht.1,ht.2])
  let hs : rad (t₀ r)^2 = 1-((d.knot:ℝ)/100)^2 := Real.sq_sqrt (Real.sqrt_pos.mp hp).le
  let hd : 0 ≤ d₀ r := by unfold d₀; positivity
  let e₁ : (d₀ r * rad (t₀ r))^2 = (d.slope:ℝ)^2 * m / 10^34 := by
    rw [mul_pow, hs, h₃, show d₀ r = (d.slope:ℝ)/10^15 from rfl]
    ring
  let e₂ : ((d₀ r + 1/10^15) * rad (t₀ r))^2 = ((d.slope:ℝ)+1)^2 * m / 10^34 := by
    rw [mul_pow, hs, h₃, show d₀ r = (d.slope:ℝ)/10^15 from rfl]
    ring
  ⟨(le_div_iff₀ hp).mpr ((sq_le_sq₀ (mul_nonneg hd hp.le) zero_le_one).mp (by
      rw [e₁,one_pow]
      exact (div_le_one (by positivity)).mpr h₄)),
    (div_lt_iff₀ hp).mpr ((sq_lt_sq₀ zero_le_one
      (mul_nonneg (add_nonneg hd (by positivity)) hp.le)).mp (by
        rw [e₂,one_pow]
        exact (one_lt_div (by positivity)).mpr h₅))⟩

open Leaf in
/-- A tensor certificate at an actual point, allowing arbitrary positive
dyadic polynomial scale and any choice of the signed linear multiplier. -/
theorem marked_leaf {ι : Type} [Fintype ι]
    {i j : Fin 19} {t u v σ e : ℝ}
    (ht : t₀ i ≤ t) (ht' : t ≤ t₀ j) (hd : 0 ≤ det u v t) (hs : σ = -1 ∨ σ = 1)
    (w : ι → ℝ) (hw : ∑ k, w k = 1) (h0 : ∀ k, 0 ≤ w k)
    (p q l h : ι → ℤ) (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 < b) {s : ℝ} (hscale : 0 < s)
    (haz : (a:ℝ) ≤ (grid:ℝ)*Real.sqrt (det u v t))
    (hzb : (grid:ℝ)*Real.sqrt (det u v t) ≤ b)
    (hl : avg w (fun k => (l k:ℝ)*grid) ≤ ((grid:ℝ)*Real.sqrt (det u v t))^2)
    (hu : ((grid:ℝ)*Real.sqrt (det u v t))^2 ≤ avg w (fun k => (h k:ℝ)*grid))
    (hp : avg w (fun k => (p k:ℝ)*grid) ≤ Pmix i j t u v e * s * grid)
    (hq : avg w (fun k => (q k:ℝ)) ≤ Qmix i j t u v σ * s)
    (test : ∀ k, row (p k) (q k) (l k) (h k) a b c) :
    0 ≤ blend i j t (Lstar i t u v σ e) (Lstar j t u v σ e) :=
  (integer_leaf w hw h0 p q l h a b c ha hb hscale haz hzb hl hu hp hq test).trans_eq
    (split_blend e ht ht' hd hs).symm
end
end Thomson18.Marked

