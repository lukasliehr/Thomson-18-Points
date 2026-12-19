import T18.WholeRoots
import T18.WholeCombine
import T18.TreeLedger
import T18.QueueReduction

/-! Gluing the graph word, referral and residual lists. All pending
inequalities refer to the keys and tags of the actual records. -/

namespace Thomson18.Whole
open Queue CAP.Enum
noncomputable section

def MapCover (xs : List Block) : Prop :=
  ∀ X, Competitive X → ∃ (σ : Equiv.Perm Label) (b : Block), b ∈ xs ∧
    ∃ i, i < b.n ∧ Realizes (X ∘ σ) (key b i)

def Rejects (g : Nat) : Prop := ∀ X, Competitive X → Realizes X g → False

def PriceChecks (xs : List Block) : Prop :=
  ∀ b ∈ xs, ∀ i, i < b.n → 1 ≤ tag b i → tag b i ≤ 9 → Rejects (key b i)

def FactorChecks (xs : List Block) (degree : Nat) : Prop :=
  ∀ b ∈ xs, ∀ i, i < b.n → tag b i = degree + 5 → Rejects (key b i)

structure Routes (xs : List Block) : Prop where
  price : PriceChecks xs
  five : FactorChecks xs 5
  six : FactorChecks xs 6

theorem goes_to_root {xs : List Block} {n c : Nat} (summary : Summary xs n c)
    (proofs : Routes xs) {b : Block} (hb : b ∈ xs) {i : Nat} (hi : i < b.n)
    {Y : Configuration} (hy : Competitive Y) (hg : Realizes Y (key b i)) : key b i ∈ Tree.roots :=
  let h := flat_of_ok ((allList_iff _ _).mp summary.okRows b hb) hi
  h.elim
    (fun eq => (proofs.price b hb i hi eq.1 eq.2 _ hy hg).elim)
    (fun e => e.elim
      (fun eq => (proofs.five b hb i hi eq _ hy hg).elim)
      (fun e' => e'.elim
        (fun eq => (proofs.six b hb i hi eq _ hy hg).elim)
        (fun eq => eq.2.symm ▸ root_mem eq.1)))

def FirstCut : Prop := ∀ t ∈ Tree.archive, Rejects t.target

theorem to_queue {xs : List Block} {n c : Nat} (summary : Summary xs n c)
    (maps : MapCover xs) (proofs : Routes xs) (ht : FirstCut) : QueueCover :=
  fun X hx =>
    let ⟨σ,b,hb,i,hi,hg⟩ := maps X hx
    let hY := competitive_perm hx σ
    let hk := goes_to_root summary proofs hb hi hY hg
    let hr := Tree.complete.mem_iff.mp hk
    List.mem_append.mp hr |>.elim
      (fun he =>
        let ⟨t,ht',eq⟩ := List.mem_map.mp he
        (ht t ht' _ hY (eq.symm ▸ hg)).elim)
      (fun he => ⟨σ,key b i,he,hg⟩)

end
end Thomson18.Whole
