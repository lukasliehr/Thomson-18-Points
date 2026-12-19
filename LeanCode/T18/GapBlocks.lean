import T18.MatrixForm
import T18.GapProcrustes

/-! Convert the natural 54-coordinate quadratic form to 3 by 3 blocks. -/
namespace Thomson18.LocalMatrix
open scoped RealInnerProductSpace
open Finset Matrix
noncomputable section

/-- Stack the three Euclidean coordinates of each displacement consecutively. -/
def stack (d : Configuration) (r : Fin 54) := d (unstack r).1 (unstack r).2

def blockForm (A : Fin 3 → Fin 3 → ℝ) (x y : Point) : ℝ :=
  ∑ k, ∑ l, x k * (A k l * y l)

theorem block_add (A B : Fin 3 → Fin 3 → ℝ) (x y : Point) :
    blockForm (fun k l => A k l + B k l) x y = blockForm A x y + blockForm B x y := by
  simp only [blockForm, add_mul, mul_add, sum_add_distrib]

theorem block_sub (A B : Fin 3 → Fin 3 → ℝ) (x y : Point) :
    blockForm (fun k l => A k l - B k l) x y = blockForm A x y - blockForm B x y := by
  simp only [blockForm, sub_mul, mul_sub, sum_sub_distrib]

theorem block_sum (A : Label → Fin 3 → Fin 3 → ℝ) (x y : Point) :
    blockForm (fun k l => ∑ t, A t k l) x y = ∑ t, blockForm (A t) x y :=
  let f := fun k l t => x k * (A t k l * y l)
  calc
    _ = ∑ k, ∑ l, ∑ t, f k l t := by simp only [blockForm, f, sum_mul, mul_sum]
    _ = ∑ k, ∑ t, ∑ l, f k l t := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem block_diag (a : ℝ) (x y : Point) :
    blockForm (fun k l => if k = l then a else 0) x y = a * ⟪x,y⟫ := by
  simp only [blockForm, ite_mul, mul_ite, zero_mul, sum_ite_eq, mem_univ,
    if_true, PiLp.inner_apply, Real.inner_apply, mul_sum, mul_comm, mul_left_comm]

theorem block_outer (a : ℝ) (u v x y : Point) :
    blockForm (fun k l => a * u k * v l) x y = a * ⟪u,x⟫ * ⟪v,y⟫ :=
  let he : ∀ z w : Point, ⟪z,w⟫ = ∑ k, z k * w k := fun z w => by
    simp [PiLp.inner_apply, mul_comm]
  calc
    _ = ∑ k, ∑ l, (a * (u k * x k)) * (v l * y l) :=
      sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    _ = _ := by rw [he, he, mul_sum _ _ a, sum_mul_sum]

private theorem unstack_sum (f : Label → Fin 3 → ℝ) :
    ∑ r, f (unstack r).1 (unstack r).2 = ∑ i, ∑ k, f i k :=
  let g := fun w : Label × Fin 3 => f w.1 w.2
  (Equiv.sum_comp unstack g).trans (Fintype.sum_prod_type g)

theorem stack_norm (d : Configuration) :
    stack d ⬝ᵥ stack d = ∑ i, ‖d i‖^2 :=
  calc
    _ = ∑ i, ∑ k, d i k * d i k := unstack_sum (fun i k => d i k * d i k)
    _ = _ := sum_congr rfl fun i _ => by
      simpa only [PiLp.inner_apply, Real.inner_apply] using real_inner_self_eq_norm_sq (d i)

theorem stack_form (X d : Configuration) :
    stack d ⬝ᵥ H X *ᵥ stack d =
      ∑ i, ∑ j, blockForm (fun k l => entry X i k j l) (d i) (d j) :=
  let f := fun i k j l => d i k * (entry X i k j l * d j l)
  calc
    _ = ∑ r, ∑ c, f (unstack r).1 (unstack r).2 (unstack c).1 (unstack c).2 :=
      sum_congr rfl fun _ _ => mul_sum _ _ _
    _ = ∑ r, ∑ j, ∑ l, f (unstack r).1 (unstack r).2 j l :=
      sum_congr rfl fun r _ => unstack_sum (f (unstack r).1 (unstack r).2)
    _ = ∑ i, ∑ k, ∑ j, ∑ l, f i k j l := unstack_sum (fun i k => ∑ j, ∑ l, f i k j l)
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem positive_evaluation {X : Configuration}
    (h : (H X - (1/50:ℝ) • (1 : Matrix (Fin 54) (Fin 54) ℝ)).PosDef)
    (d : Configuration) :
    (∑ i, ‖d i‖^2)/50 ≤ ∑ i, ∑ j, blockForm (fun k l => entry X i k j l) (d i) (d j) :=
  let hn := h.posSemidef.dotProduct_mulVec_nonneg (stack d)
  let he : 0 ≤ stack d ⬝ᵥ H X *ᵥ stack d - 1/50 * (∑ i, ‖d i‖^2) := by
    simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, stack_norm] using hn
  calc
    _ = 1/50 * (∑ i, ‖d i‖^2) := by ring
    _ ≤ _ := (sub_nonneg.mp he).trans_eq (stack_form X d)
end
end Thomson18.LocalMatrix

