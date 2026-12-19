import T18.WholeRef

noncomputable section
namespace Thomson18.Whole
open CAP.Enum

structure Summary (xs : List Block) (n c : Nat) : Prop where
  okRows : allList (ok rootWord) xs = true
  size : Totals xs n
  census : counts xs = c

private theorem fold_add (f : Block → Nat) (q : Nat) : ∀ xs : List Block,
    xs.foldr (fun b s => f b + s) q = xs.foldr (fun b s => f b + s) 0 + q
  | [] => (Nat.zero_add _).symm
  | x::xs => (congrArg (f x + ·) (fold_add f q xs)).trans (Nat.add_assoc _ _ _).symm

theorem append_sum (f : Block → Nat) {u v : Nat} {xs ys : List Block}
    (h : xs.foldr (fun b s => f b + s) 0 = u)
    (k : ys.foldr (fun b s => f b + s) 0 = v) :
    (xs ++ ys).foldr (fun b s => f b + s) 0 = u + v := by
  rw [List.foldr_append,k,fold_add f,h]

theorem join {xs ys : List Block} {n m c d : Nat} (p : Summary xs n c)
    (q : Summary ys m d) : Summary (xs ++ ys) (n+m) (c+d) :=
  ⟨accept_append p.okRows q.okRows, append_sum Block.n p.size q.size,
   append_sum (fun b => tally b b.n) p.census q.census⟩

end Thomson18.Whole
