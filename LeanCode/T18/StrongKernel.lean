import T18.TreeKernel

/-! Larger first-order tree witnesses for C10. Big trees split into small
subtrees. The checked box at every entry point is inherited from the
path to the root, not supplied as an additional premise. -/
namespace Thomson18.Strong
open Tree
noncomputable section

inductive Plan where
  | batch (n code : Nat)
  | fork (i k : Nat) (l r : Plan)

def size : Plan → Nat
  | .batch n _ => n
  | .fork _ _ l r => size l + size r

def interior (i k : Nat) (b : Box) : Bool :=
  (Nat.blt i 153 && Nat.blt k 33) && (Nat.blt (b i).1 k && Nat.blt k (b i).2)

inductive Verified : Plan → Box → Prop
  | batch {n t : Nat} {b : Box} (h : shape 101 n t b = true) : Verified (.batch n t) b
  | fork {i k : Nat} {l r : Plan} {b : Box}
      (h : interior i k b = true) (left : Verified l (below b i k))
      (right : Verified r (above b i k)) : Verified (.fork i k l r) b

def Checked (xs : List (Nat × Plan)) : Prop := ∀ s ∈ xs, Verified s.2 full

theorem prepend {z : Nat} {p : Plan} {xs : List (Nat × Plan)}
    (hp : Verified p full) (hx : Checked xs) : Checked ((z,p) :: xs) :=
  fun s hs => (List.mem_cons.mp hs).elim (fun e => e.symm ▸ hp) (hx s)

end
end Thomson18.Strong

