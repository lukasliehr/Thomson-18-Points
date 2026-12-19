import T18.DrawingEmbedPacked
import T18.DrawingEmbedDebtWalk

/-! A stable continuation interface for concrete split layers. -/
noncomputable section
open Thomson18.Drawing
open scoped Classical
namespace Thomson18.Generation.Orders

def Remaining (n : ℕ) (frontier : List Graph) (xs : List Whole.Block) : Prop :=
  ∃ lists : ℕ → List Graph, lists n = frontier ∧
    (∀ k, n ≤ k → k < 18 → ∃ high, Priority.Layer high k (lists k) (lists (k+1))) ∧
    Deletion.Debt.Walks xs (lists 18)

theorem reached_of_cover {n : ℕ} {frontier : List Graph} (lo : 6 ≤ n) (hi : n < 18)
    (cover : Covers n frontier) : Priority.Reached n frontier :=
  fun G m hc hs hn hw _ =>
    have state : Stack n G :=
      have size : (support G).card = n-6+6 := by omega
      (show n-6+6 = n by omega) ▸ reduce_mesh (n-6) G m hc hs size hw
    cover G (state.built hi.le (fun e => False.elim (hi.ne e)))

theorem finish {n : ℕ} {frontier : List Graph} {xs : List Whole.Block}
    (lo : 6 ≤ n) (hi : n ≤ 18) (prev : Priority.Reached n frontier)
    (h : Remaining n frontier xs) : Cover.Traversal xs :=
  have ⟨lists,base,levels,walk⟩ := h
  have go : ∀ k, n ≤ k → k ≤ 18 → Priority.Reached k (lists k) :=
    fun k ge le => by
      induction k,ge using Nat.le_induction with
      | base => rw [base]; exact prev
      | succ k hk ih =>
        obtain ⟨flag,hf⟩ := levels k hk le
        exact (ih (by omega)).step (by omega) le hf
  have final := go 18 hi le_rfl
  fun T A d hs hd path env bound =>
    if cut : Cover.CutPair A.edge then Or.inr (Or.inr cut)
    else
      have hl := linked_of_no_cut hs.sphere.toRegular path cut
      have ⟨g,hg,p,read⟩ := Priority.root final hs hl
      have ⟨blocks,t,sub,ht⟩ := walk g hg
      have good := Deletion.Debt.viable_of_possible read (Deletion.Debt.possible path hs.sphere.toRegular env hd)
      have origin : Deletion.Debt.Ready blocks (5-d+d) T p := by
        rw [Nat.sub_add_cancel hd]
        exact ⟨g,[],t,read,by simp [Deletion.Records],
          by simpa [Deletion.Debt.no_bypass good] using ht⟩
      have henv : A.Envelope (5-d) :=
        ⟨fun i => le_trans (env.1 i) (by omega),env.2.1,le_trans env.2.2 (by omega)⟩
      have self : Deletion.Debt.Goal A (5-d) := ⟨A,0,Nat.zero_le _,.start,env⟩
      have ⟨_,_,_,rd,_,ok⟩ := Deletion.Debt.Ready.descend path henv self origin
      (Deletion.verdict rd env (by omega) _ (Deletion.Debt.scan_here ok)).extend sub

#print axioms finish
end Thomson18.Generation.Orders

