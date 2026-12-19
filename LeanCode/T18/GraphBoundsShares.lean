import T18.GraphBoundsCounts

/-! The residual share in the four marked classes is the unused amount
divided by the number of occurrences of the residual triple type. -/
noncomputable section
namespace Thomson18.Crossing.Price
open scoped RealInnerProductSpace
open CAP.Wsos CAP.ThreePoint Finset


def allTypes : Finset Tri := {.SSD,.SXX,.DXX,.XXY,.YYY}

private theorem all_types (t : Tri) : t ∈ allTypes := by
  cases t <;> decide

theorem weighted (i j : Label) (hij : i ≠ j) (f : Tri → ℝ) :
    (∑ k, if i ≠ k ∧ j ≠ k then f (typ i j k) else 0) =
      ∑ t ∈ allTypes, (mult (kind i j) t : ℝ) * f t :=
  have he (t : Tri) : (∑ k, if i ≠ k ∧ j ≠ k ∧ typ i j k = t then f t else 0) =
      (mult (kind i j) t : ℝ) * f t := by
    simp only [← count_check t i j hij, count,tally_eq,Nat.cast_sum,sum_mul,
      Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul]
  have hk (k : Label) : (if i ≠ k ∧ j ≠ k then f (typ i j k) else 0) =
      ∑ t ∈ allTypes, if i ≠ k ∧ j ≠ k ∧ typ i j k = t then f t else 0 := by
    simp only [← and_assoc, ite_and, sum_ite_irrel, sum_ite_eq, all_types,
      if_true,sum_const_zero]
  calc
    _ = ∑ k, ∑ t ∈ allTypes, if i ≠ k ∧ j ≠ k ∧ typ i j k = t then f t else 0 :=
      sum_congr rfl fun k _ => hk k
    _ = _ := sum_comm.trans (sum_congr rfl fun t _ => he t)

def share (A : ℝ) (F : Tri → ℝ) : Kind → Tri → ℝ
  | .side, .SXX => (A-2*F .SSD)/14
  | .diagonal, .DXX => (A-2*F .SSD)/14
  | .inter, .XXY => (A-2*F .SXX-F .DXX)/13
  | .ordinary, .YYY => (A-4*F .XXY)/12
  | _, t => F t

theorem per_type (A : ℝ) (F : Tri → ℝ) (p : Kind) :
    ∑ t ∈ allTypes, (mult p t : ℝ) * share A F p t = A := by
  cases p <;> simp [allTypes,share,mult] <;> ring

theorem share_exact (i j : Label) (hij : i ≠ j) (A : ℝ) (F : Tri → ℝ) :
    (∑ k, if i ≠ k ∧ j ≠ k then share A F (kind i j) (typ i j k) else 0) = A :=
  (weighted i j hij (share A F (kind i j))).trans (per_type A F _)


end Thomson18.Crossing.Price

