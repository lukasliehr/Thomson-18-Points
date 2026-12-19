import T18.MarkedCellPolynomial

/-! # Folding the two unmarked chords and deleting the common determinant test
All endpoint interpolation and both orientations are evaluated at the
actual anchor product. Only the two lateral chords are permuted. -/
namespace Thomson18.Marked.Cell
noncomputable section
open scoped Classical

theorem common_range : ∀ i : Fin 19, (endpoint i).common = 1 →
    25 ≤ (endpoint i).knot ∧ (endpoint i).knot ≤ 45 := by decide +kernel

theorem common_det {u v t : ℝ} (hu : Interval u) (hv : Interval v)
    (h₁ : 37/100 ≤ u) (h₂ : 37/100 ≤ v)
    (ht : 25/100 ≤ t) (ht' : t ≤ 45/100) : 1/10 ≤ det u v t :=
  have pu : 446/1000 ≤ 1-u^2 := by
    nlinarith only [hu.2,h₁]
  have pv : 446/1000 ≤ 1-v^2 := by
    nlinarith only [hv.2,h₂]
  have hp := mul_le_mul pu pv (by norm_num) ((by norm_num : (0:ℝ) ≤ 446/1000).trans pu)
  have huv := mul_le_mul hu.2 hv.2 ((by norm_num : (0:ℝ) ≤ 37/100).trans h₂) (by norm_num)
  have h₀ := mul_le_mul h₁ h₂ (by norm_num) ((by norm_num : (0:ℝ) ≤ 37/100).trans h₁)
  have hsq : (t-u*v)^2 ≤ ((314:ℝ)/1000)^2 := by
    have hle : |t-u*v| ≤ 314/1000 := abs_le.mpr ⟨by linarith only [ht,huv],
      by linarith only [ht',h₀]⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
  have he : det u v t = (1-u^2)*(1-v^2)-(t-u*v)^2 := by unfold det; ring
  by linarith only [hp,hsq,he]

structure HalfBox (i j : Fin 19) (x y z : ℝ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hl : t₀ i ≤ Poly.dot x
  hr : Poly.dot x ≤ t₀ j
  u : Interval (Poly.dot y)
  v : Interval (Poly.dot z)
  order : Poly.dot y ≤ Poly.dot z

variable {i j : Fin 19} {x y z σ e : ℝ}

theorem chart_common (h : Adjacent 1 i j) (c : HalfBox i j x y z)
    (hy : 37/100 ≤ Poly.dot y) : Chart i j x y z :=
  have h₁ : (25:ℝ) ≤ (endpoint i).knot := by exact_mod_cast (common_range i h.left).1
  have h₂ : ((endpoint j).knot:ℝ) ≤ 45 := by exact_mod_cast (common_range j h.right).2
  have hl : 25 / 100 ≤ t₀ i := div_le_div_of_nonneg_right h₁ (by norm_num)
  have hr : t₀ j ≤ 45 / 100 := div_le_div_of_nonneg_right h₂ (by norm_num)
  have hd := common_det c.u c.v hy (hy.trans c.order) (hl.trans c.hl) (c.hr.trans hr)
  ⟨c.hx,c.hy,c.hz,c.hl,c.hr,c.u,c.v,(by norm_num : (0:ℝ) ≤ 1/10).trans hd⟩

theorem chart_swap (c : Chart i j x y z) : Chart i j x z y :=
  ⟨c.hx,c.hz,c.hy,c.hl,c.hr,c.v,c.u,
    c.hd.trans_eq (by unfold det; ring)⟩

theorem cleared_score (c : Chart i j x y z) (hσ : σ = -1 ∨ σ = 1) (e : ℝ) :
    Poly.left i j x y z e + Poly.right i j x y z σ *
      Real.sqrt (det (Poly.dot y) (Poly.dot z) (Poly.dot x)) =
    Poly.denom x y z * blend i j (Poly.dot x)
      (Lstar i (Poly.dot x) (Poly.dot y) (Poly.dot z) σ e)
      (Lstar j (Poly.dot x) (Poly.dot y) (Poly.dot z) σ e) :=
  (Poly.clearing i j c.hx c.hy c.hz σ e).trans
    (congrArg (Poly.denom x y z * ·) (split_blend e c.hl c.hr c.hd hσ).symm)

theorem cleared_swap (c : Chart i j x y z) (hσ : σ = -1 ∨ σ = 1) (e : ℝ) :
    Poly.left i j x y z e + Poly.right i j x y z σ *
      Real.sqrt (det (Poly.dot y) (Poly.dot z) (Poly.dot x)) =
    Poly.left i j x z y e + Poly.right i j x z y σ *
      Real.sqrt (det (Poly.dot z) (Poly.dot y) (Poly.dot x)) := by
  rw [cleared_score c hσ, cleared_score (chart_swap c) hσ,
    special_symm i (Poly.dot x) (Poly.dot y) (Poly.dot z),
    special_symm j (Poly.dot x) (Poly.dot y) (Poly.dot z),
    show Poly.denom x y z = Poly.denom x z y from by unfold Poly.denom; ring]

/-- The common box needs no determinant filter or second contact lower bound. -/
structure Folded : Prop where
  zero : ∀ i j, Adjacent 0 i j → ∀ x y z, Chart i j x y z →
    Poly.dot y ≤ Poly.dot z → Poly.dot y ≤ 37/100 →
    ¬ Covers (otherCells i.val) x y z → 0 ≤ Poly.left i j x y z 0
  both : ∀ i j, Adjacent 1 i j → ∀ x y z, Chart i j x y z →
    Poly.dot y ≤ Poly.dot z → Poly.dot y ≤ 37/100 →
    ¬ Covers (otherCells i.val) x y z →
    twoSigns (Poly.left i j x y z 0) (Poly.right i j x y z 1)
      (det (Poly.dot y) (Poly.dot z) (Poly.dot x))
  common : ∀ i j, Adjacent 1 i j → ∀ x y z, HalfBox i j x y z →
    37/100 ≤ Poly.dot y → ¬ Covers (bothCells i.val) x y z →
    positiveSign (Poly.left i j x y z 1) (Poly.right i j x y z 1)
      (det (Poly.dot y) (Poly.dot z) (Poly.dot x))

variable {n : ℕ}
theorem sorted_positive (h : Folded) (hij : Adjacent n i j) (C : Chart i j x y z)
    (hord : Poly.dot y ≤ Poly.dot z) (hc : Cases n (Poly.dot y) (Poly.dot z) σ e) :
    0 ≤ Poly.left i j x y z e + Poly.right i j x y z σ *
      Real.sqrt (det (Poly.dot y) (Poly.dot z) (Poly.dot x)) :=
  if ok : Covers (signedCells i e) x y z then marked hij hc ok
  else
    hc.elim (fun h₁ =>
      have hbox : HalfBox i j x y z := ⟨C.hx,C.hy,C.hz,C.hl,C.hr,C.u,C.v,hord⟩
      have he := h.common i j (h₁.1 ▸ hij) x y z hbox h₁.2.2.1
        (by simpa [signedCells,h₁.2.1] using ok)
      by simpa only [h₁.2.1,h₁.2.2.2.2] using (one_iff C.hd).mp he)
      (fun h₀ =>
        have hc' : ¬ Covers (otherCells i.val) x y z := by simpa [signedCells,h₀.1] using ok
        if hzero : n = 0 then
          have h₁ : Adjacent 0 i j := hzero ▸ hij
          by simpa only [h₀.1,zero_right h₁,zero_mul,add_zero] using h.zero i j h₁ x y z C hord h₀.2.1 hc'
        else
          have hb : n ≤ 1 := hij.left ▸ (metadata_spec i).1
          have h₁ : Adjacent 1 i j := (show n = 1 by omega) ▸ hij
          have he := (two_iff C.hd).mp (h.both i j h₁ x y z C hord h₀.2.1 hc')
          h₀.2.2.elim
            (fun hs => by simpa [h₀.1,hs,Poly.right,sub_eq_add_neg] using he.1)
            (fun hs => by simpa only [h₀.1,hs] using he.2))

theorem foldedChecks (h : Folded) : Poly.MarkedChecks :=
  fun n i j hij x y z σ e hx hy hz hl hu hv hw hd hc =>
    let C : Chart i j x y z := ⟨hx,hy,hz,hl,hu,hv,hw,hd⟩
    (le_total (Poly.dot y) (Poly.dot z)).elim (fun ho => sorted_positive h hij C ho hc)
      (fun ho =>
        have hσ : σ = -1 ∨ σ = 1 := hc.elim (fun a => .inr a.2.2.2.2) (fun a => a.2.2)
        have hw' : Cases n (Poly.dot z) (Poly.dot y) σ e :=
          hc.elim (fun a => .inl ⟨a.1,a.2.1,a.2.2.2.1,a.2.2.1,a.2.2.2.2⟩)
            (fun a => .inr ⟨a.1,ho.trans a.2.1,a.2.2⟩)
        (sorted_positive h hij (chart_swap C) ho hw').trans_eq (cleared_swap C hσ e).symm)

theorem folded_iff : Folded ↔ PolynomialRemaining :=
  ⟨fun h => polynomial_of (fun n i j hij x y z σ e hx hy hz hl hu hv hw hd hc _ =>
     foldedChecks h n i j hij x y z σ e hx hy hz hl hu hv hw hd hc),
   fun h =>
     ⟨fun i j hij x y z c _ => h.zero i j hij x y z c,
      fun i j hij x y z c _ => h.both i j hij x y z c,
      fun i j hij x y z c hy => h.common i j hij x y z (chart_common hij c hy) hy
        (hy.trans c.order)⟩⟩

#print axioms folded_iff
#print axioms foldedChecks
end
end Thomson18.Marked.Cell

