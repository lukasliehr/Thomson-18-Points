import T18.GraphBoundsBernLift

/-! # A paired Bernstein certificate for one product cell of degree twelve

The two packed arrays describe lower bounds on the slack and the
negative Gram determinant, with binomial factors included. The arithmetic
test acts on these actual numbers. The separate enclosure proof must
identify them with the cell of the unary approximation. -/
namespace Thomson18.Marked.Box12.Tree
open CAP CAP.Bernstein Thomson18.Crossing.Bern
noncomputable section

structure Cell where
  width : Nat
  bias : Nat
  X : Nat
  Y : Nat
  tree : Cut

def base (r : Cell) : Params := ⟨12,r.width,r.width-2,0,r.bias,0,1,0,1,0,1,0,1,0,1,0,1⟩
def cfg (r : Cell) : Compression := ⟨r.width,r.bias,1,12⟩

def accepts (r : Cell) :=
  budget (base r) (cfg r) && smallOk (base r) (cfg r) r.X &&
    smallOk (base r) (cfg r) r.Y && valid (slim (base r) (cfg r)) r.tree r.X r.Y

def value (r : Cell) (packed : ℕ) (u v : ℕ → ℝ) :=
  Phi 13 (hwω 12 u v) (slot r.width packed) - (r.bias:ℝ) * Jv 12 u v

theorem sound {r : Cell} (h : accepts r = true)
    (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hy : value r r.Y u v ≤ 0) : 0 ≤ value r r.X u v :=
  let ⟨pre,pass⟩ := Bool.and_eq_true_iff.mp h
  let ⟨pre',ys⟩ := Bool.and_eq_true_iff.mp pre
  let ⟨budgetOK,xs⟩ := Bool.and_eq_true_iff.mp pre'
  have cap : Capacity (base r) (cfg r) := capacity budgetOK
  let ⟨xpack,xbound⟩ := small_rep cap xs
  let ⟨ypack,ybound⟩ := small_rep cap ys
  have safe := valid_safe _ cap.pre r.tree r.X r.Y pass
  le_of_not_gt fun hx =>
    safe u v hu hv
      ⟨slot r.width r.X,xpack,xbound,(sub_neg.mp hx).le,fun _ => sub_neg.mp hx⟩
      ⟨slot r.width r.Y,ypack,ybound,sub_nonpos.mp hy,fun hfalse => False.elim (by contradiction)⟩

#print axioms sound
end
end Thomson18.Marked.Box12.Tree

