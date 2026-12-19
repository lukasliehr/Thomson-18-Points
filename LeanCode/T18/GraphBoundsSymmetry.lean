import T18.GraphBoundsTriple
import T18.GraphBoundsBudget

/-! The analytical distribution uses ordered triples. The five certificate
patterns suffice because the tests are invariant under a simultaneous
permutation of their vertices and three product coordinates. -/
noncomputable section
namespace Thomson18.Crossing.Price
open scoped RealInnerProductSpace
open CAP.Wsos CAP.ThreePoint Finset

open Labelled

theorem q_symm (u v w : ℝ) : ∀ n : ℕ, Zonal.Q n u v w = Zonal.Q n v u w
  | 0 => by simp [Zonal.Q]
  | 1 => by simp [Zonal.Q,mul_comm]
  | n+2 => by
    rw [Zonal.Q_step,Zonal.Q_step,q_symm u v w n,q_symm u v w (n+1)]
    ring

theorem zsymm (i j : Label) (t : ℝ) : zonalAt i j t = zonalAt j i t := by
  simp only [zonalAt, Labelled.gram_entry,mul_comm]

theorem term_symm (i j k : Label) (a : Fin 11) (x y z : ℝ) :
    term i j k a x y z = term i k j a y x z :=
  have h (r s : Fin 13) : Labelled.gram (factor (marked i) a) 48 r s =
      Labelled.gram (factor (marked i) a) 48 s r :=
    by simpa using (gram_psd (factor (marked i) a) 48).isHermitian.apply s r
  by
    rw [term,term,q_symm x y z,Finset.sum_comm]
    exact congrArg (· * _) (sum_congr rfl fun b _ =>
      sum_congr rfl fun c _ => by rw [h b c]; ring)

theorem kernel_symm (i j k : Label) (x y z : ℝ) :
    kernel i j k x y z = kernel i k j y x z :=
  sum_congr rfl fun _ _ => term_symm _ _ _ _ _ _ _

theorem upper_symm (i j k : Label) (x y z : ℝ) :
    upper i j k x y z = upper i k j y x z := by
  rw [upper,upper,kernel_symm i j k,add_comm]

theorem portion_symm (i j : Label) (x : ℝ) : portion i j x = portion j i x := by
  rw [portion,portion,kind_symm i j,zsymm i j]; ring

set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

theorem typ12 : ∀ i j k : Label, typ i j k = typ j i k := by decide +kernel
theorem typ23 : ∀ i j k : Label, typ i j k = typ i k j := by decide +kernel

theorem offered_symm (i j k : Label) (x : ℝ) :
    offered i j k x = offered j i k x := by
  rw [offered,offered,kind_symm i j,portion_symm i j,typ12 i j k]

theorem test12 (i j k : Label) (x y z : ℝ) :
    test i j k x y z = test j i k x z y := by
  rw [test,test,offered_symm i j k,upper_symm k i j]; ring

theorem test23 (i j k : Label) (x y z : ℝ) :
    test i j k x y z = test i k j y x z := by
  rw [test,test,offered_symm j k i,upper_symm i j k]; ring

def Good (i j k : Label) : Prop :=
  ∀ x ∈ interval (kind i j), ∀ y ∈ interval (kind i k), ∀ z ∈ interval (kind j k),
    0 ≤ 1+2*x*y*z-x^2-y^2-z^2 → tripleCost i j k ≤ test i j k x y z

theorem swap12 {i j k : Label} (h : Good j i k) : Good i j k :=
  fun x hx y hy z hz hd =>
    have h' := h x (by rw [kind_symm j i]; exact hx) z hz y hy (by linarith only [hd])
    by rw [test12,tripleCost,typ12 i j k]; exact h'

theorem swap23 {i j k : Label} (h : Good i k j) : Good i j k :=
  fun x hx y hy z hz hd =>
    have h' := h y hy x hx z (by rw [kind_symm k j]; exact hz) (by linarith only [hd])
    by rw [test23,tripleCost,typ23 i j k]; exact h'


end Thomson18.Crossing.Price

