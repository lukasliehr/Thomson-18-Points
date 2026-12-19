import T18.MarkedCellZero
import T18.MarkedCellCoverage
/-! # Exact radical-free sign tests on the remaining marked domains
The two orientations share one pair of polynomial inequalities. The
positive orientation alone has a separate three-case test. At a zero
common count the entire imaginary term was proved identically zero. -/
noncomputable section
namespace Thomson18.Marked.Cell
open scoped Classical

def twoSigns (p q δ : ℝ) : Prop := 0 ≤ p ∧ q^2*δ ≤ p^2
def positiveSign (p q δ : ℝ) : Prop :=
  (0 ≤ p ∧ 0 ≤ q) ∨ twoSigns p q δ ∨ (0 ≤ q ∧ p^2 ≤ q^2*δ)

variable {p q δ : ℝ}
theorem two_iff (hd : 0 ≤ δ) :
    twoSigns p q δ ↔ 0 ≤ p-q*Real.sqrt δ ∧ 0 ≤ p+q*Real.sqrt δ :=
  have hsq : |q*Real.sqrt δ|^2 = q^2*δ := by rw [sq_abs,mul_pow,Real.sq_sqrt hd]
  ⟨fun h =>
    have hle := abs_le.mp ((sq_le_sq₀ (abs_nonneg _) h.1).mp (hsq.trans_le h.2))
    ⟨sub_nonneg.mpr hle.2, by linarith only [hle.1]⟩,
   fun h =>
    have hp : 0 ≤ p := by linarith only [h.1,h.2]
    have hle : |q*Real.sqrt δ| ≤ p := abs_le.mpr
      ⟨by linarith only [h.2],sub_nonneg.mp h.1⟩
    ⟨hp, hsq.symm.trans_le ((sq_le_sq₀ (abs_nonneg _) hp).mpr hle)⟩⟩

theorem one_iff (hd : 0 ≤ δ) : positiveSign p q δ ↔ 0 ≤ p + q*Real.sqrt δ :=
  have hsq : (q*Real.sqrt δ)^2 = q^2*δ := by rw [mul_pow, Real.sq_sqrt hd]
  ⟨fun h =>
    h.elim (fun e => add_nonneg e.1 (mul_nonneg e.2 (Real.sqrt_nonneg _)))
      (fun h' => h'.elim (fun e => ((two_iff hd).mp e).2)
        (fun e =>
          have hle : |p| ≤ q * Real.sqrt δ :=
            (sq_le_sq₀ (abs_nonneg _) (mul_nonneg e.1 (Real.sqrt_nonneg _))).mp
              ((sq_abs p).trans_le (e.2.trans_eq hsq.symm))
          by linarith only [(abs_le.mp hle).1])),
   fun h =>
    if hp : 0 ≤ p then
      if hq : 0 ≤ q then Or.inl ⟨hp,hq⟩
      else
        have hn := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hq) (Real.sqrt_nonneg δ)
        Or.inr (Or.inl ((two_iff hd).mpr ⟨sub_nonneg.mpr (hn.trans hp),h⟩))
    else
      have hl : -p ≤ q * Real.sqrt δ := by linarith only [h]
      have ht : 0 < -p := neg_pos.mpr (lt_of_not_ge hp)
      have hq := pos_of_mul_pos_left (ht.trans_le hl) (Real.sqrt_nonneg _)
      have he := (sq_le_sq₀ ht.le (ht.trans_le hl).le).mpr hl
      Or.inr (Or.inr ⟨hq.le,(neg_sq p).symm.trans_le (he.trans_eq hsq)⟩)⟩

structure Chart (i j : Fin 19) (x y z : ℝ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hl : t₀ i ≤ Poly.dot x
  hr : Poly.dot x ≤ t₀ j
  u : Interval (Poly.dot y)
  v : Interval (Poly.dot z)
  hd : 0 ≤ det (Poly.dot y) (Poly.dot z) (Poly.dot x)

structure PolynomialRemaining : Prop where
  zero : ∀ i j, Adjacent 0 i j → ∀ x y z, Chart i j x y z →
    Poly.dot y ≤ 37/100 → ¬ Covers (otherCells i.val) x y z →
    0 ≤ Poly.left i j x y z 0
  both : ∀ i j, Adjacent 1 i j → ∀ x y z, Chart i j x y z →
    Poly.dot y ≤ 37/100 → ¬ Covers (otherCells i.val) x y z →
    twoSigns (Poly.left i j x y z 0) (Poly.right i j x y z 1)
      (det (Poly.dot y) (Poly.dot z) (Poly.dot x))
  common : ∀ i j, Adjacent 1 i j → ∀ x y z, Chart i j x y z →
    37/100 ≤ Poly.dot y → 37/100 ≤ Poly.dot z → ¬ Covers (bothCells i.val) x y z →
    positiveSign (Poly.left i j x y z 1) (Poly.right i j x y z 1)
      (det (Poly.dot y) (Poly.dot z) (Poly.dot x))

theorem of_polynomial (h : PolynomialRemaining) : MarkedRemaining :=
  fun m i j hij x y z σ e hx hy hz hl hu hv hw hd hc hrest =>
    have C : Chart i j x y z := ⟨hx,hy,hz,hl,hu,hv,hw,hd⟩
    hc.elim (fun h₁ =>
      have he := h.common i j (h₁.1 ▸ hij) x y z C h₁.2.2.1 h₁.2.2.2.1
        (by simpa [signedCells,h₁.2.1] using hrest)
      by simpa only [h₁.2.1,h₁.2.2.2.2] using (one_iff hd).mp he)
      (fun h₀ =>
        have hc' : ¬Covers (otherCells i.val) x y z := by simpa [signedCells,h₀.1] using hrest
        if hzero : m = 0 then
          have h₁ : Adjacent 0 i j := hzero ▸ hij
          by simpa only [h₀.1,zero_right h₁,zero_mul,add_zero] using h.zero i j h₁ x y z C h₀.2.1 hc'
        else
          have hb : m ≤ 1 := hij.left ▸ (metadata_spec i).1
          have h₁ : Adjacent 1 i j := (show m = 1 by omega) ▸ hij
          have he := (two_iff hd).mp (h.both i j h₁ x y z C h₀.2.1 hc')
          h₀.2.2.elim
            (fun hs => by simpa [h₀.1,hs,Poly.right,sub_eq_add_neg] using he.1)
            (fun hs => by simpa only [h₀.1,hs] using he.2))

theorem polynomial_of (h : MarkedRemaining) : PolynomialRemaining where
  zero i j hij x y z c hy hout :=
    have hh := h 0 i j hij x y z 1 0 c.hx c.hy c.hz c.hl c.hr c.u c.v c.hd
      (.inr ⟨rfl,hy,.inr rfl⟩) (by simpa [signedCells] using hout)
    by simpa only [zero_right hij,zero_mul,add_zero] using hh
  both i j hij x y z c hy hout :=
    have hp := h 1 i j hij x y z 1 0 c.hx c.hy c.hz c.hl c.hr c.u c.v c.hd
      (.inr ⟨rfl,hy,.inr rfl⟩) (by simpa [signedCells] using hout)
    have hm := h 1 i j hij x y z (-1) 0 c.hx c.hy c.hz c.hl c.hr c.u c.v c.hd
      (.inr ⟨rfl,hy,.inl rfl⟩) (by simpa [signedCells] using hout)
    (two_iff c.hd).mpr ⟨by simpa [Poly.right,sub_eq_add_neg] using hm,hp⟩
  common i j hij x y z c hy hz hout :=
    (one_iff c.hd).mpr (h 1 i j hij x y z 1 1 c.hx c.hy c.hz c.hl c.hr c.u c.v c.hd
      (.inl ⟨rfl,rfl,hy,hz,rfl⟩) (by simpa [signedCells] using hout))

theorem polynomial_iff : PolynomialRemaining ↔ MarkedRemaining :=
  ⟨of_polynomial,polynomial_of⟩

theorem polynomialChecks (h : PolynomialRemaining) : Poly.MarkedChecks :=
  markedChecks (of_polynomial h)

#print axioms polynomial_iff
#print axioms polynomialChecks
end Thomson18.Marked.Cell

