import T18.HistogramModel

noncomputable section
namespace Thomson18.Histogram
open scoped RealInnerProductSpace Classical
open Finset CAP.Wsos CAP.ThreePoint Labelled DrawingCounts DrawingCounts.Triple Crossing

variable {Y : Configuration} {i j k : Label} {r : Index}

/-! Bound each occurrence of an inverse cube by the error in the
univariate approximation to that edge class. -/
def loss (r : Index) (a b : Bool) (u v w : ℝ) :=
  (w-u*v)*fn r a u*deriv r b v - Trial.mass (rad r a).st * radius r b

def mixed (r : Index) (a b : Bool) (u v w : ℝ) :=
  form r a b u v w - (loss r a b u v w + loss r b a v u w)/2

def estimate (r : Index) (a b c : Bool) (u v w : ℝ) :=
  share r a b c u + share r b a c v + share r c a b w -
  2*(mixed r a b u v w + mixed r a c u w v + mixed r b c v w u)

/-- The three univariate checks in the chord coordinate. -/
def RadialCheck (r : Index) (a : Bool) : Prop :=
  ∀ x : ℝ, 0 < x → 1-x^2/2 ∈ domain a →
    let t := 1-x^2/2
    x * term r a t ≤ 1 + (1+t)*fn r a t ∧
    x^3 * (deriv r a t - radius r a) ≤ 1 ∧ 1 ≤ x^3 * (deriv r a t + radius r a)

/-- A three-variable inequality on a closed Gram domain. -/
def TripleCheck (r : Index) (a b c : Bool) : Prop :=
  ∀ u ∈ domain a, ∀ v ∈ domain b, ∀ w ∈ domain c,
    0 ≤ 1 + 2*u*v*w - u^2 - v^2 - w^2 →
      Prices.floorVal (Prices.offers r) ≤ estimate r a b c u v w

structure Tests (r : Index) : Prop where
  radial : ∀ a, RadialCheck r a
  t0 : TripleCheck r false false false
  t1 : TripleCheck r false false true
  t2 : TripleCheck r false true true
  t3 : TripleCheck r true true true

def Checks : Prop := ∀ r, Tests r

theorem inside {a : Bool} {u : ℝ} (hu : u ∈ domain a) : |scale a u| ≤ 1 :=
  have hp : 0 < hi a - lo a := by cases a <;> norm_num [hi,lo]
  abs_le.mpr ⟨(le_div_iff₀ hp).mpr (by linarith only [hu.1]),
    (div_le_iff₀ hp).mpr (by linarith only [hu.2])⟩

theorem within (ha : Admissible Y) (hc : Price.Cap Y) {i j : Label} (hn : i ≠ j) :
    ⟪Y i,Y j⟫ ∈ domain (edge Y i j) :=
  if hm : j ∈ neighbors Y i then
    have hh := (mem_neighbors.mp hm).2
    by rw [edge,decide_eq_true hm,domain,lo,hi]
       norm_num at hh ⊢
       exact ⟨hh,(hc i j hn).trans (by norm_num)⟩
  else
    have hh : ⟪Y i,Y j⟫ ≤ 0.37 :=
      le_of_not_ge fun he => hm (mem_neighbors.mpr ⟨hn.symm,he⟩)
    by rw [edge,decide_eq_false hm,domain,lo,hi]
       norm_num at hh ⊢
       exact ⟨Star.dot_lower ha i j,hh⟩

structure Panel (r : Index) (Y : Configuration) : Prop where
  adm : Admissible Y
  boxes : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ∈ domain (edge Y i j)
  pair : ∀ i j, i ≠ j → term r (edge Y i j) ⟪Y i,Y j⟫ ≤
    (1+(1+⟪Y i,Y j⟫)*fn r (edge Y i j) ⟪Y i,Y j⟫)*‖Y i-Y j‖⁻¹
  cube : ∀ i j, i ≠ j →
    |deriv r (edge Y i j) ⟪Y i,Y j⟫ - (‖Y i-Y j‖⁻¹)^3| ≤ radius r (edge Y i j)

theorem of_tests (ha : Admissible Y) (hc : Price.Cap Y) (ht : Tests r) : Panel r Y :=
  have hb : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ∈ domain (edge Y i j) :=
    fun _ _ h => within ha hc h
  have hp (i j : Label) (h : i ≠ j) : 0 < ‖Y i-Y j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne h))
  have htest (i j : Label) (h : i ≠ j) :
      let x := ‖Y i-Y j‖
      let t := ⟪Y i,Y j⟫
      let a := edge Y i j
      x * term r a t ≤ 1 + (1+t)*fn r a t ∧
      x^3 * (deriv r a t - radius r a) ≤ 1 ∧ 1 ≤ x^3 * (deriv r a t + radius r a) :=
    have he : 1-‖Y i-Y j‖^2/2 = ⟪Y i,Y j⟫ := by
      rw [norm_sub_sq_real,ha.2 i,ha.2 j]
      ring
    by simpa only [he] using ht.radial (edge Y i j) _ (hp i j h) (he.symm ▸ hb i j h)
  ⟨ha,hb,
    fun i j h => by
      rw [← div_eq_mul_inv,le_div_iff₀ (hp i j h),mul_comm]
      exact (htest i j h).1,
    fun i j h =>
      have h₁ := (htest i j h).2.1
      have h₂ := (htest i j h).2.2
      have hh := pow_pos (hp i j h) 3
      have e : ‖Y i-Y j‖^3 * (‖Y i-Y j‖⁻¹)^3 = 1 := by rw [inv_pow,mul_inv_cancel₀ hh.ne']
      abs_le.mpr ⟨by linarith only [le_of_mul_le_mul_left (e.trans_le h₂) hh],
        by linarith only [le_of_mul_le_mul_left (h₁.trans_eq e.symm) hh]⟩⟩

theorem pair_bound (hp : Panel r Y) (hd : Degrees Y) (hn : i ≠ j) :
    Labelled.K (net r Y) (distribute r Y) (Prices.zoneSeries Y (Prices.offers r).Z 1)
      (Prices.extra (Prices.columns r) Y) i j ≤ ‖Y i-Y j‖⁻¹ := by
  rw [Labelled.K,allocated,share_sum r hd hn,net_pair r hp.adm hn,← Trial.zone_eq,amount]
  linarith only [hp.pair i j hn]

end Thomson18.Histogram

