import T18.MarkedPositive

/-! The 16 consecutive product bands and interpolation of the two complete tests. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

structure Adjacent (m : ℕ) (p q : Fin 19) : Prop where
  next : p.val + 1 = q.val
  nocentral : p.val ≠ 4
  left : (endpoint p).common = m
  right : (endpoint q).common = m
  lt : (endpoint p).knot < (endpoint q).knot


def Covered (m : ℕ) (t : ℝ) : Prop :=
  ∃ p q, Adjacent m p q ∧ t₀ p ≤ t ∧ t ≤ t₀ q

def Span (m : ℕ) (a b : ℤ) : Prop :=
  ∀ t : ℝ, a / 100 ≤ t → t ≤ b / 100 → Covered m t

private theorem span_step {m : ℕ} {a b : ℤ} {p q : Fin 19}
    (h : Adjacent m p q) (ha : (endpoint p).knot = a) (hb : (endpoint q).knot = b) :
    Span m a b :=
  fun _ hl hu => ⟨p,q,h, by simpa only [t₀,ha] using hl, by simpa only [t₀,hb] using hu⟩

private theorem span_join {m : ℕ} {a b c : ℤ} (h : Span m a b) (h' : Span m b c) :
    Span m a c :=
  fun t hl hu => (le_total t (b/100:ℝ)).elim (h t hl) (fun hmid => h' t hmid hu)

theorem span0 : Span 0 (-18) (-8) :=
  let h0 : Span 0 (-18) (-16) :=
    span_step (p := 0) (q := 1) (by constructor <;> decide +kernel) rfl rfl
  let h1 : Span 0 (-16) (-14) :=
    span_step (p := 1) (q := 2) (by constructor <;> decide +kernel) rfl rfl
  let h2 : Span 0 (-14) (-12) :=
    span_step (p := 2) (q := 3) (by constructor <;> decide +kernel) rfl rfl
  let h3 : Span 0 (-12) (-8) :=
    span_step (p := 3) (q := 4) (by constructor <;> decide +kernel) rfl rfl
  span_join h0 (span_join h1 (span_join h2 h3))

theorem span1 : Span 0 (56) (60) :=
  let h5 : Span 0 (56) (58) :=
    span_step (p := 5) (q := 6) (by constructor <;> decide +kernel) rfl rfl
  let h6 : Span 0 (58) (60) :=
    span_step (p := 6) (q := 7) (by constructor <;> decide +kernel) rfl rfl
  span_join h5 h6

theorem span2 : Span 1 (25) (45) :=
  let h8 : Span 1 (25) (27) :=
    span_step (p := 8) (q := 9) (by constructor <;> decide +kernel) rfl rfl
  let h9 : Span 1 (27) (29) :=
    span_step (p := 9) (q := 10) (by constructor <;> decide +kernel) rfl rfl
  let h10 : Span 1 (29) (31) :=
    span_step (p := 10) (q := 11) (by constructor <;> decide +kernel) rfl rfl
  let h11 : Span 1 (31) (33) :=
    span_step (p := 11) (q := 12) (by constructor <;> decide +kernel) rfl rfl
  let h12 : Span 1 (33) (35) :=
    span_step (p := 12) (q := 13) (by constructor <;> decide +kernel) rfl rfl
  let h13 : Span 1 (35) (37) :=
    span_step (p := 13) (q := 14) (by constructor <;> decide +kernel) rfl rfl
  let h14 : Span 1 (37) (39) :=
    span_step (p := 14) (q := 15) (by constructor <;> decide +kernel) rfl rfl
  let h15 : Span 1 (39) (41) :=
    span_step (p := 15) (q := 16) (by constructor <;> decide +kernel) rfl rfl
  let h16 : Span 1 (41) (43) :=
    span_step (p := 16) (q := 17) (by constructor <;> decide +kernel) rfl rfl
  let h17 : Span 1 (43) (45) :=
    span_step (p := 17) (q := 18) (by constructor <;> decide +kernel) rfl rfl
  span_join h8 (span_join h9 (span_join h10 (span_join h11 (span_join h12 (span_join h13 (span_join h14 (span_join h15 (span_join h16 h17))))))))

theorem band_zero {t : ℝ} (h : -(18:ℝ)/100 ≤ t) (k : t ≤ (60:ℝ)/100)
    (hcentral : t < -8/100 ∨ 56/100 < t) : Covered 0 t :=
  hcentral.elim
    (fun h₁ => span0 t (by simpa using h) (by simpa using h₁.le))
    (fun h₂ => span1 t (by simpa using h₂.le) (by simpa using k))

theorem band_one {t : ℝ} (h : (25:ℝ)/100 ≤ t) (k : t ≤ (45:ℝ)/100) :
    Covered 1 t :=
  span2 t (by simpa using h) (by simpa using k)

def blend (p q : Fin 19) (t x y : ℝ) : ℝ :=
  ((t₀ q - t) * x + (t - t₀ p) * y) / (t₀ q - t₀ p)

/-- Both endpoints use the actual value of t. No sign condition is imposed
on the individual marked slacks. -/
theorem exclude {ι : Type} (S : Finset ι) (v : Fin 19 → ι → ℝ)
    {E t : ℝ} {m : ℕ} (he : E ≤ U)
    (bound : ∀ r, (endpoint r).common = m → ∑ z ∈ S, v r z ≤ E - 816 * b₀ r)
    (nonneg : ∀ p q, Adjacent m p q → t₀ p ≤ t → t ≤ t₀ q →
      ∀ z ∈ S, 0 ≤ blend p q t (v p z) (v q z)) :
    ¬ Covered m t :=
  fun ⟨p,q,ha,hl,hu⟩ =>
    let strict : ∀ r, (endpoint r).common = m → ∑ z ∈ S, v r z < 0 :=
      fun r hr => (bound r hr).trans_lt (sub_neg.mpr (he.trans_lt (bound_exceeds r)))
    let ht : t₀ p < t₀ q := div_lt_div_of_pos_right (Int.cast_lt.mpr ha.lt) (by norm_num)
    let hn : 0 ≤ (t₀ q - t) * (∑ z ∈ S, v p z) + (t - t₀ p) * (∑ z ∈ S, v q z) :=
      calc
        _ ≤ ∑ z ∈ S, ((t₀ q - t) * v p z + (t - t₀ p) * v q z) :=
          sum_nonneg fun z hz => by
            simpa only [zero_mul] using
              (le_div_iff₀ (sub_pos.mpr ht)).mp (nonneg p q ha hl hu z hz)
        _ = _ := by rw [sum_add_distrib, mul_sum, mul_sum]
    let hp := strict p ha.left
    let hq := strict q ha.right
    let hm : (t₀ q-t) * (∑ z ∈ S, v p z) + (t-t₀ p) * (∑ z ∈ S, v q z) < 0 :=
      (lt_or_eq_of_le hu).elim
        (fun h => add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr h) hp)
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hq.le))
        (fun h => add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hp.le)
          (mul_neg_of_pos_of_neg (sub_pos.mpr (ht.trans_eq h.symm)) hq))
    (not_lt_of_ge hn) hm
end
end Thomson18.Marked

