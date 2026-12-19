import T18.MarkedForms
import T18.LabelledRoot

/-! A common normal and the explicit tangent coordinates of the two anchors. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

open Queue

def cross (x y : Point) : Point :=
  !₂[x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

theorem cross_dot (x y z : Point) :
    ⟪cross x y,z⟫ = z 0*(x 1*y 2-x 2*y 1) +
      (z 1*(x 2*y 0-x 0*y 2) + z 2*(x 0*y 1-x 1*y 0)) :=
  Zonal.point_dot _ _

theorem cross_orth_left (x y : Point) : ⟪cross x y,x⟫ = 0 := by
  rw [cross_dot]
  ring

theorem cross_orth_right (x y : Point) : ⟪cross x y,y⟫ = 0 := by
  rw [cross_dot]
  ring

private theorem cross_sq (x y : Point) :
    ‖cross x y‖^2 = ‖x‖^2*‖y‖^2 - ⟪x,y⟫^2 :=
  let h : ‖cross x y‖^2 =
      (x 1*y 2-x 2*y 1)^2 + ((x 2*y 0-x 0*y 2)^2 + (x 0*y 1-x 1*y 0)^2) := by
    rw [← real_inner_self_eq_norm_sq, cross_dot, sq, sq, sq]
    rfl
  by
    rw [h, ← real_inner_self_eq_norm_sq x, ← real_inner_self_eq_norm_sq y,
      Zonal.point_dot, Zonal.point_dot, Zonal.point_dot]
    ring

def dt (Y : Configuration) (a b : Label) := Real.sqrt (1-⟪Y a,Y b⟫^2)

def unitNormal (Y : Configuration) (a b : Label) : Point :=
  (dt Y a b)⁻¹ • cross (Y a) (Y b)

open scoped Classical in
def orient (Y : Configuration) (a b : Label) : Point :=
  let n := unitNormal Y a b
  if ∃ k ∈ both Y a b, ⟪n,Y k⟫ < 0 then -n else n

theorem orient_side {Y : Configuration} {a b : Label} (h : (both Y a b).card ≤ 1)
    {k : Label} (hk : k ∈ both Y a b) : 0 ≤ ⟪orient Y a b,Y k⟫ :=
  let n := unitNormal Y a b
  if hn : ∃ j ∈ both Y a b, ⟪n,Y j⟫ < 0 then
    let ⟨j,hj,hneg⟩ := hn
    let e : j = k := card_le_one.mp h j hj k hk
    let h' : ⟪n,Y k⟫ < 0 := e ▸ hneg
    by simpa only [orient, show (∃ j ∈ both Y a b, ⟪unitNormal Y a b,Y j⟫ < 0) from hn,
      if_true, inner_neg_left, n] using neg_nonneg.mpr h'.le
  else
    let h' : 0 ≤ ⟪n,Y k⟫ := le_of_not_gt fun h' => hn ⟨k,hk,h'⟩
    by simpa only [orient, show ¬(∃ j ∈ both Y a b, ⟪unitNormal Y a b,Y j⟫ < 0) from hn,
      if_false,n] using h'

theorem orient_orth (Y : Configuration) (a b : Label) :
    ⟪orient Y a b,Y a⟫ = 0 ∧ ⟪orient Y a b,Y b⟫ = 0 :=
  let h : ⟪unitNormal Y a b,Y a⟫ = 0 ∧ ⟪unitNormal Y a b,Y b⟫ = 0 :=
    by simp [unitNormal, real_inner_smul_left, cross_orth_left, cross_orth_right]
  by simp only [orient]; split <;> simp [h.1,h.2]

theorem dt_eq {Y : Configuration} (hy : Admissible Y) (a b : Label) :
    dt Y a b = ‖cross (Y a) (Y b)‖ :=
  (congrArg Real.sqrt (show 1-⟪Y a,Y b⟫^2 = ‖cross (Y a) (Y b)‖^2 from by
    rw [cross_sq, hy.2 a, hy.2 b, one_pow, one_mul])).trans (Real.sqrt_sq (norm_nonneg _))

theorem orient_norm {Y : Configuration} (hy : Admissible Y) {a b : Label}
    (hp : 0 < dt Y a b) : ‖orient Y a b‖ = 1 :=
  let h₁ : ‖unitNormal Y a b‖ = 1 := by
    rw [unitNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      ← dt_eq hy, inv_mul_cancel₀ hp.ne']
  by simp only [orient]; split <;> simp [h₁]

def anchorAngle (Y : Configuration) (n : Point) (i j k : Label) : ℂ :=
  ⟨(⟪Y j,Y k⟫ - ⟪Y i,Y j⟫ * ⟪Y i,Y k⟫)/dt Y i j, ⟪n,Y k⟫⟩

def phases (Y : Configuration) (hy : Admissible Y) (a b : Label) : Angle :=
  fun i k =>
    if i = a then anchorAngle Y (orient Y a b) a b k
    else if i = b then anchorAngle Y (orient Y a b) b a k
    else Zonal.az ((Labelled.north (hy.2 i)).choose (Y k))
end
end Thomson18.Marked

