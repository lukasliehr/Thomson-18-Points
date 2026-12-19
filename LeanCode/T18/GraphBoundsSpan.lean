import T18.GraphBoundsOpposite

/-! Every eligible apex lies off the plane of the base. In dimension
three one cannot put three such apices on mutually opposite sides. -/
noncomputable section
namespace Thomson18.Crossing
open scoped RealInnerProductSpace
open Finset

open Submodule

variable {Y : Configuration} {i j p q r : Label}

private theorem base_independent (hs : Scene Y) (he : i ≠ j)
    (hij : 0.37 ≤ ⟪Y i,Y j⟫) : LinearIndependent ℝ ![Y i,Y j] :=
  have hn : Y j ≠ 0 := norm_ne_zero_iff.mp ((hs.admissible.2 j).trans_ne one_ne_zero)
  have no : ∀ a : ℝ, a • Y j ≠ Y i :=
    fun a h =>
      have hnorm : |a| = 1 := by
        simpa only [norm_smul, Real.norm_eq_abs, hs.admissible.2, mul_one] using congrArg norm h
      have hd : ⟪Y i,Y j⟫ = a := by
        rw [← h,real_inner_smul_left,real_inner_self_eq_norm_sq,hs.admissible.2,one_pow,mul_one]
      have ht : 0 ≤ a := by linarith only [hij,hd]
      have ha := (abs_of_nonneg ht).symm.trans hnorm
      by linarith only [ha,hd,hs.cap _ _ he]
  linearIndependent_fin2.mpr ⟨hn,no⟩

theorem span_apex (hs : Scene Y) (he : i ≠ j) (hij : 0.37 ≤ ⟪Y i,Y j⟫)
    (hp : Apex Y i j p) (hq : Apex Y i j q) (hn : p ≠ q) (z : Point) :
    ∃ a b c : ℝ, z = a • Y p + b • Y i + c • Y j :=
  have hind : Y p ∉ span ℝ (Set.range ![Y i,Y j]) :=
    fun hmem =>
      let ⟨a,ha⟩ := (mem_span_range_iff_exists_fun ℝ).mp hmem
      have hv : a 0 • Y i + a 1 • Y j = Y p := by
        simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using ha
      opposite hs he hij hp hq hn (b := a 0) (c := a 1) le_rfl (by rw [zero_smul,zero_add,hv])
  have hl : LinearIndependent ℝ ![Y p,Y i,Y j] := (base_independent hs he hij).finCons hind
  have htop := hl.span_eq_top_of_card_eq_finrank (by simp [Point])
  have hz : z ∈ span ℝ (Set.range ![Y p,Y i,Y j]) := htop.symm ▸ mem_top
  let ⟨a,ha⟩ := (mem_span_range_iff_exists_fun ℝ).mp hz
  ⟨a 0,a 1,a 2,by rw [Fin.sum_univ_three] at ha; exact ha.symm⟩

private theorem eliminate {P Q R X Z : Point} {a b c d e f : ℝ} (hd : d < 0)
    (hp : P = a • R + b • X + c • Z) (hq : Q = d • R + e • X + f • Z) :
    P = (a/d) • Q + (b-a/d*e) • X + (c-a/d*f) • Z := by
  rw [hp,hq,smul_add,smul_add,smul_smul,smul_smul,smul_smul,div_mul_cancel₀ _ hd.ne] <;>
    module

theorem no_three (hs : Scene Y) (he : i ≠ j) (hij : 0.37 ≤ ⟪Y i,Y j⟫)
    (hp : Apex Y i j p) (hq : Apex Y i j q) (hr : Apex Y i j r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : False :=
  let ⟨a,_,_,ha⟩ := span_apex hs he hij hr hp hpr.symm (Y p)
  let ⟨d,_,_,hd⟩ := span_apex hs he hij hr hp hpr.symm (Y q)
  have ha' : a < 0 := lt_of_not_ge fun h => opposite hs he hij hp hr hpr h ha
  have hd' : d < 0 := lt_of_not_ge fun h => opposite hs he hij hq hr hqr h hd
  opposite hs he hij hp hq hpq (div_nonneg_of_nonpos ha'.le hd'.le) (eliminate hd' ha hd)

end Thomson18.Crossing

