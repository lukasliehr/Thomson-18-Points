import T18.GapDefs
import T18.GapProcrustes

/-! Alignment with the prescribed radius in §10.1. -/
noncomputable section
namespace Thomson18.Gap
open scoped RealInnerProductSpace
open Finset

open Matrix

theorem inner_sq_bound (x y : Point) : ⟪x, y⟫^2 ≤ ‖x‖^2 * ‖y‖^2 := by
  simpa only [sq_abs, mul_pow] using
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      (abs_real_inner_le_norm x y)

private theorem dot_inner (x y : Point) : Align.dot x.ofLp y.ofLp = ⟪x, y⟫ := by
  simp [Align.dot, PiLp.inner_apply, mul_comm]

private theorem orth_inner {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ orthogonalGroup (Fin 3) ℝ) (x y : Point) :
    ⟪(toLpLin 2 2 U) x, (toLpLin 2 2 U) y⟫ = ⟪x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply,
    star_trivial, dotProduct_mulVec, ← mulVec_transpose,
    mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).mp hU, one_mulVec]

private def orthEquiv {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ orthogonalGroup (Fin 3) ℝ) : Point ≃ₗᵢ[ℝ] Point :=
  let f := (toLpLin 2 2 U).isometryOfInner (orth_inner hU)
  LinearIsometryEquiv.ofSurjective f
    (fun y => ⟨(toLpLin 2 2 Uᵀ) y, show (toLpLin 2 2 U) _ = y from by
       simp only [toLpLin_apply, mulVec_mulVec,
         (mem_orthogonalGroup_iff _ _).mp hU, one_mulVec, WithLp.toLp_ofLp]⟩)

private theorem gauge_sub {X Z : Configuration}
    (hs : ∀ k l, ∑ i, Z i k * X i l = ∑ i, Z i l * X i k) :
    Gauge X (Z - X) :=
  fun k l => by simp only [Pi.sub_apply, PiLp.sub_apply, sub_mul, sum_sub_distrib,
    hs k l, mul_comm (X _ k) (X _ l)]

private theorem radius {D A B G : ℝ}
    (hD : 0 ≤ D) (hF : 595/100 * D ≤ A)
    (hB : B ≤ D^2)
    (h1 : 2/3 * A ≤ G)
    (h2 : 2 * A - B ≤ G)
    (hδ : G < 2*(3/100)^2) :
    D ≤ (1/80)^2 :=
  let hd : D ≤ 1/1000 := by linarith
  by nlinarith [mul_nonneg (sub_nonneg.mpr hd) hD]


private theorem frame_sum {X : Configuration} (hf : Frame X) (d : Configuration) :
    595/100 * (∑ i, ‖d i‖^2) ≤ ∑ i, ∑ j, ⟪X i, d j⟫^2 :=
  calc
    _ = ∑ j, 595/100 * ‖d j‖^2 := mul_sum _ _ _
    _ ≤ ∑ j, ∑ i, ⟪X i, d j⟫^2 := sum_le_sum fun j _ => hf (d j)
    _ = _ := sum_comm

theorem inner_sum_bound (d : Configuration) :
    ∑ i, ∑ j, ⟪d i, d j⟫^2 ≤ (∑ i, ‖d i‖^2)^2 :=
  calc
    _ ≤ ∑ i, ∑ j, ‖d i‖^2 * ‖d j‖^2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => inner_sq_bound _ _
    _ = _ := by rw [sq (∑ i, ‖d i‖^2), sum_mul_sum]

private theorem aligned_radius {X Z : Configuration} (hf : Frame X)
    (hs : ∀ k l, ∑ i, Z i k * X i l = ∑ i, Z i l * X i k)
    (hp : ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * ∑ i, Z i k * X i l)
    (hδ : (∑ i, ∑ j, (⟪Z i, Z j⟫ - ⟪X i, X j⟫)^2) < 2*(3/100:ℝ)^2) :
    ∑ i, ‖(Z - X) i‖^2 ≤ (1/80:ℝ)^2 :=
  let x := fun i => (X i).ofLp
  let z := fun i => (Z i).ofLp
  let hp' := Align.procrustes x z hs hp
  let hd : ∀ i, Align.dsub z x i = ((Z-X) i).ofLp := fun _ => rfl
  radius (sum_nonneg fun _ _ => sq_nonneg _) (frame_sum hf (Z - X))
    (inner_sum_bound (Z - X))
    (by simpa only [hd, x, z, dot_inner] using hp'.1)
    (by simpa only [hd, x, z, dot_inner] using hp'.2) hδ

/-- The optimal orthogonal transformation makes the displacement orthogonal
to rotations and puts it inside the radius required by the local certificate. -/
theorem alignment {X Y : Configuration} (hf : Frame X)
    (hδ : (∑ i, ∑ j, (⟪Y i, Y j⟫ - ⟪X i, X j⟫)^2) < 2*(3/100:ℝ)^2) :
    ∃ Q : Point ≃ₗᵢ[ℝ] Point,
      Gauge X (Q ∘ Y - X) ∧ ∑ i, ‖(Q ∘ Y - X) i‖^2 ≤ (1/80:ℝ)^2 :=
  let ⟨U, hU, hs, hp⟩ := Align.exists_align (fun i => (Y i).ofLp) (fun i => (X i).ofLp)
  let Q := orthEquiv hU
  let Z : Configuration := Q ∘ Y
  let hs' : ∀ k l, ∑ i, Z i k * X i l = ∑ i, Z i l * X i k := hs
  let hp' : ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * ∑ i, Z i k * X i l := hp
  ⟨Q, gauge_sub hs', aligned_radius hf hs' hp'
    (by simpa only [Z, Function.comp_apply, Q.inner_map_map] using hδ)⟩

end Thomson18.Gap

