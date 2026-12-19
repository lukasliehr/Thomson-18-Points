import T18.MarkedExtra
import T18.Marked

/-! Exact scalar test on actual products and a single signed square root.
Here q records whether the third point is common. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

open Queue CAP.ThreePoint
open scoped Classical

def normalScalar (t u v σ : ℝ) := σ * Real.sqrt (det u v t) / rad t

def correctionVal (r : Fin 19) (t u v z q : ℝ) :=
  let d := endpoint r
  ((d.opening:ℝ)/2^52) *
    ((chord u)^3*(v - t*u) + (chord v)^3*(u-t*v) + (1+t)*chord t/16) +
  ((d.normal:ℝ)/2^52 * d₀ r * rad t) * (((chord u)^3 + (chord v)^3)*z) +
  ((d.charge:ℝ)/2^52) * (q - (d.common:ℝ)/16)

def Lstar (r : Fin 19) (t u v σ q : ℝ) :=
  let z := normalScalar t u v σ
  L r t u v + 816 * τ r / 16 + correctionVal r t u v z q + bonus r t u v z

theorem correction_eq (r : Fin 19) {Y : Configuration} (hy : Admissible Y)
    (a b k : Label) (n : Point) :
    correction r Y n a b k =
      correctionVal r ⟪Y a,Y b⟫ ⟪Y a,Y k⟫ ⟪Y b,Y k⟫ ⟪n,Y k⟫ (countTerm Y a b k) := by
  simp only [correction, opening, correctionVal, chord_eq hy, tangentProduct, rad,
    real_inner_comm (Y a) (Y b)]

theorem special_eq (r : Fin 19) {Y : Configuration} (hy : Admissible Y)
    {a b k : Label} (hd : 0 < dt Y a b) (h : a ≠ b) (hk : k ∈ rest a b) :
    special r Y (orient Y a b) a b (phases Y hy a b) k =
      Lstar r ⟪Y a,Y b⟫ ⟪Y a,Y k⟫ ⟪Y b,Y k⟫ (sign ⟪orient Y a b,Y k⟫) (countTerm Y a b k) :=
  let h₀ : Distinct3 a b k := ⟨h,mem_rest.mp hk⟩
  let he : normalScalar ⟪Y a,Y b⟫ ⟪Y a,Y k⟫ ⟪Y b,Y k⟫ (sign ⟪orient Y a b,Y k⟫) =
      ⟪orient Y a b,Y k⟫ := (normal_value hy hd k).symm
  by rw [special, ordinary_eq r hy hd h₀, correction_eq r hy, bonus_eq r hy hd h hk,
    Lstar, he]

def Interval (u : ℝ) := -1 ≤ u ∧ u ≤ 744/1000

theorem interval {Y : Configuration} (hy : Admissible Y) (hc : Cap Y)
    {i j : Label} (h : i ≠ j) : Interval ⟪Y i,Y j⟫ :=
  let ha : |⟪Y i,Y j⟫| ≤ 1 := by simpa [hy.2] using abs_real_inner_le_norm (Y i) (Y j)
  ⟨(abs_le.mp ha).1,hc i j h⟩

theorem det_nonneg {Y : Configuration} (hy : Admissible Y) (i j k : Label) :
    0 ≤ det ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ :=
  Labelled.gram_nonneg (hy.2 i) (hy.2 j) (hy.2 k)

/-- Three-product test for the ordinary slack. -/
def OrdinaryTest : Prop :=
  ∀ r u v w, Interval u → Interval v → Interval w → 0 ≤ det u v w → 0 ≤ L r u v w

/-- The oriented normal is nonnegative on the sole common vertex.
For the noncommon case, either variable may be the smaller one. -/
def Regime (m : ℕ) (u v σ q : ℝ) : Prop :=
  (m = 1 ∧ q = 1 ∧ 37/100 ≤ u ∧ 37/100 ≤ v ∧ σ = 1) ∨
  (q = 0 ∧ (u ≤ 37/100 ∨ v ≤ 37/100) ∧ (σ = -1 ∨ σ = 1))

def SpecialTest : Prop :=
  ∀ m p q, Adjacent m p q → ∀ t u v σ c : ℝ, t₀ p ≤ t → t ≤ t₀ q →
    Interval u → Interval v → 0 ≤ det u v t → Regime m u v σ c →
      0 ≤ blend p q t (Lstar p t u v σ c) (Lstar q t u v σ c)

theorem regime {Y : Configuration} {a b k : Label} (h : (both Y a b).card ≤ 1)
    (hk : k ∈ rest a b) :
    Regime (both Y a b).card ⟪Y a,Y k⟫ ⟪Y b,Y k⟫
      (sign ⟪orient Y a b,Y k⟫) (countTerm Y a b k) :=
  if ht : k ∈ both Y a b then
    let e := (mem_filter.mp ht).2
    let hm := le_antisymm h (card_pos.mpr ⟨k,ht⟩)
    let hsg := orient_side h ht
    Or.inl ⟨hm,by simp [countTerm,ht],e.1.2,e.2.2,by simp [sign,not_lt_of_ge hsg]⟩
  else
    let hm : ¬(37/100 ≤ ⟪Y a,Y k⟫ ∧ 37/100 ≤ ⟪Y b,Y k⟫) :=
      fun hc => ht (mem_filter.mpr ⟨mem_univ _,⟨(mem_rest.mp hk).1,hc.1⟩,⟨(mem_rest.mp hk).2,hc.2⟩⟩)
    Or.inr ⟨by simp [countTerm,ht],(not_and_or.mp hm).imp le_of_not_ge le_of_not_ge,
      by unfold sign; split <;> simp⟩

theorem signTests_of_scalars (ho : OrdinaryTest) (hs : SpecialTest) : SignTests :=
  fun Y hy hc a b hab hm hl hr =>
    let hd : 0 < dt Y a b := Real.sqrt_pos.mpr (by nlinarith only [hl,hr])
    let ho' : ∀ r, (endpoint r).common = (both Y a b).card →
        ∀ i j k, Distinct3 i j k → 0 ≤ ordinary r Y a b (phases Y hy a b) i j k :=
      fun r _ i j k h => (ho r _ _ _ (interval hy hc h.1) (interval hy hc h.2.1)
        (interval hy hc h.2.2) (det_nonneg hy i j k)).trans_eq (ordinary_eq r hy hd h).symm
    ⟨ho', fun p q hadj ht hu k hk =>
      let t := ⟪Y a,Y b⟫
      let u := ⟪Y a,Y k⟫
      let v := ⟪Y b,Y k⟫
      let he : 0 ≤ det u v t :=
        (det_component hy hd k).symm ▸ sq_nonneg _
      let hp := hs _ p q hadj t u v _ _ ht hu (interval hy hc (mem_rest.mp hk).1)
        (interval hy hc (mem_rest.mp hk).2) he (regime hm hk)
      by simpa only [special_eq p hy hd hab hk, special_eq q hy hd hab hk, t,u,v] using hp⟩

/-- Section 3.2 and its interface to the graph stage, with precisely the two
families of scalar inequalities singled out for numerical verification. -/
theorem geometric_of_scalars (ho : OrdinaryTest) (hs : SpecialTest)
    {Y : Configuration} (hy : Admissible Y) (hstat : Gap.Stationary Y)
    (hu : energy Y ≤ U) (hc : Cap Y) (hcentral : Central Y)
    (high : ∀ i j, i ≠ j → ¬ Contact Y i j → 35/100 ≤ ⟪Y i,Y j⟫ → 2 ≤ (thinBoth Y i j).card) :
    Geometric Y :=
  geometric (signTests_of_scalars ho hs) hy hstat hu hc hcentral high
end
end Thomson18.Marked

