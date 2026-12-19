import T18.OrderedShape
import T18.OrderedData

/-! Glue for the independent kernel reductions on short subtrees. -/
namespace Thomson18.Ordered.Replay
open CAP.Enum
noncomputable section

theorem combine {m : Move} {sym : Bool} {b : Box} {i k : Nat} {l r : Node}
    (h : interior i k b = true) (hl : replay m sym l (Tree.below b i k) = true)
    (hr : replay m sym r (Tree.above b i k) = true) :
    replay m sym (.fork i k l r) b = true :=
  Bool.and_eq_true_iff.mpr ⟨h, Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩

theorem single {j : Job} (h : fits j = true) : allList fits [j] = true :=
  Bool.and_eq_true_iff.mpr ⟨h,rfl⟩

def Checked (xs : List Job) := ∀ j ∈ xs, fits j = true
theorem join {xs ys : List Job} (hx : allList fits xs = true) (hy : Checked ys) :
    Checked (xs ++ ys) :=
  fun j hj => (List.mem_append.mp hj).elim ((allList_iff _ _).mp hx j) (hy j)

end
end Thomson18.Ordered.Replay

