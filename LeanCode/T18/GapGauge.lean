import T18.GapBlocks

/-! The rotational penalty cancels exactly on the Procrustes gauge slice. -/
namespace Thomson18.LocalMatrix
open scoped RealInnerProductSpace
open Finset Matrix
noncomputable section

private theorem rotation_block (X d : Configuration) (i j : Label) :
    blockForm (fun k l => rotation X i k j l) (d i) (d j) =
      ⟪X i,X j⟫ * ⟪d i,d j⟫ - ⟪d i,X j⟫ * ⟪X i,d j⟫ :=
  let ho : blockForm (fun k l => X i l * X j k) (d i) (d j) =
      ⟪d i,X j⟫ * ⟪X i,d j⟫ := by
    simpa only [one_mul, mul_comm (X j _) (X i _), real_inner_comm (d i) (X j)]
      using block_outer 1 (X j) (X i) (d i) (d j)
  (block_sub (fun k l => if k = l then ⟪X i,X j⟫ else 0)
    (fun k l => X i l * X j k) (d i) (d j)).trans
      (congrArg₂ (· - ·) (block_diag _ _ _) ho)

private theorem rearrange (A B C D : Configuration) :
    (∑ i, ∑ j, ⟪A i,B j⟫ * ⟪C i,D j⟫) =
      ∑ k, ∑ l, (∑ i, A i k * C i l) * (∑ j, B j k * D j l) :=
  let he : ∀ x y : Point, Gap.Align.dot x.ofLp y.ofLp = ⟪x,y⟫ := fun x y => by
    simp [Gap.Align.dot, PiLp.inner_apply, mul_comm]
  by simpa only [he] using Gap.Align.bilin (fun i => (A i).ofLp) (fun i => (B i).ofLp)
      (fun i => (C i).ofLp) (fun i => (D i).ofLp)

theorem gauge_rotation_zero {X d : Configuration} (hg : Gap.Gauge X d) :
    (∑ i, ∑ j, blockForm (fun k l => rotation X i k j l) (d i) (d j)) = 0 :=
  let eq' : ∀ k l, ∑ i, d i k * X i l = ∑ i, X i k * d i l := fun k l =>
    (hg k l).trans (sum_congr rfl fun _ _ => mul_comm _ _)
  by simp only [rotation_block, sum_sub_distrib, rearrange, eq', sub_self]

theorem gauge_form {X d : Configuration} (hg : Gap.Gauge X d) :
    (∑ i, ∑ j, blockForm (fun k l => entry X i k j l) (d i) (d j)) =
      ∑ i, ∑ j, blockForm (fun k l => interaction X i k j l) (d i) (d j) := by
  simp only [entry, block_add, sum_add_distrib, gauge_rotation_zero hg, zero_add]
end
end Thomson18.LocalMatrix

