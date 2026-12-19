import T18.DrawingEmbedPrimer

/-!
The same two logical checks as DrawingEmbedTraversal, allowing an indexed
set of bounded-size witnesses. The target lists in a local split proof
need only be subsets of the next list. The same applies to the list of
whole-scan blocks referenced by a local deletion proof.
-/
noncomputable section
open Thomson18.Queue (edge)
open Thomson18.Drawing Finset
open scoped Classical
namespace Thomson18.Generation

/-- Each input can use its own local dictionary of reply graphs. -/
def Layer (n : ℕ) (src dst : List Graph) : Prop :=
  ∀ g ∈ src, ∃ (rows : List Row) (out : List Graph), g ∈ rows.map Row.g ∧ level n rows out = true ∧ out ⊆ dst

theorem Covers.batch {n : ℕ} {src dst : List Graph} (h : Covers n src)
    (hn : 6 ≤ n ∧ n < 18) (check : Layer n src dst) : Covers (n+1) dst := by
  intro G hG
  cases hG with
  | start => omega
  | grow prev split fit =>
    obtain ⟨q,hq,hp⟩ := h _ prev
    obtain ⟨rows,out,mem,ok,sub⟩ := check q hq
    obtain ⟨t,ht,iso⟩ := split_sound hn.2 ok mem
      (split q hp (prefix_of_level ok mem)) fit
    exact ⟨t,sub ht,iso⟩

def Remaining (lists : ℕ → List Graph) : Prop :=
  lists 10 = Primer.output9 ∧ ∀ n, 10 ≤ n → n < 18 → Layer n (lists n) (lists (n+1))

theorem Remaining.final {lists : ℕ → List Graph} (h : Remaining lists) : Covers 18 (lists 18) :=
  have go : ∀ n, 10 ≤ n → n ≤ 18 → Covers n (lists n) := by
    intro n lo hi
    induction n,lo using Nat.le_induction with
    | base => rw [h.1]; exact Primer.coversTen
    | succ n hn ih => exact (ih (by omega)).batch (by omega) (h.2 n hn hi)
  go 18 (by decide) le_rfl

end Thomson18.Generation

namespace Thomson18.Deletion

theorem Outcome.extend {A : Atlas} {localBlocks xs : List Whole.Block}
    (h : Outcome localBlocks A) (sub : localBlocks ⊆ xs) : Outcome xs A :=
  h.imp_right (fun z => z.imp_left (fun ⟨p,b,hb,e⟩ => ⟨p,b,sub hb,e⟩))

/-- Each root may use its own proof tree and local whole-block dictionary. -/
def Walks (xs : List Whole.Block) (roots : List Graph) : Prop :=
  ∀ g ∈ roots, ∃ (blocks : List Whole.Block) (t : Proof), blocks ⊆ xs ∧ check blocks 5 g [] t = true

theorem traversal_batched {xs : List Whole.Block} {lists : ℕ → List Graph}
    (h : Generation.Remaining lists) (walk : Walks xs (lists 18)) : Cover.Traversal xs :=
  fun T A d hs hd path env bound =>
    if cut : Cover.CutPair A.edge then Or.inr (Or.inr cut)
    else
      have hl := Generation.linked_of_no_cut hs.sphere.toRegular path cut
      have ⟨g,hg,p,read⟩ := Generation.seed_covered h.final hs hl
      have ⟨blocks,t,sub,ht⟩ := walk g hg
      have root : Checked blocks (5-d+d) T p := by
        rw [Nat.sub_add_cancel hd]
        exact ⟨g,[],t,read,by simp [Records],ht⟩
      have henv : A.Envelope (5-d) :=
        ⟨fun i => le_trans (env.1 i) (by omega),env.2.1,le_trans env.2.2 (by omega)⟩
      ((Checked.descend path henv root).terminal env (by omega)).extend sub

#print axioms traversal_batched
end Thomson18.Deletion

