import T18.OrderedTinyClosed
import T18.OrderedTinyTailOriginal
import T18.OrderedTinyTailReused
import T18.OrderedTinyTailRelabeled
import T18.VectorBlocks

/-! All 841 original tag-ten positions in ordinary deficit three, block 112.
The three types of certificates are checked in separate arithmetic modules.
Each membership proof below still refers to the original block. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryTail
open CAP.Enum Queue
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 44000

abbrev actual := Original.b

theorem trits (hc : ∀ X, Competitive X → Cover.Constraints X) :
    Covers actual (Reused.Costs.rs.map Tiny.Ordinary.ordinal) := by
  intro i hi _ X hx hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  have ht := (allList_iff
    (Tiny.Ordinary.testUsing (Tiny.run Tiny.Ordinary.bank) Reused.b)
    Reused.Costs.rs).mp Reused.Costs.proven r hr
  exact Tiny.sound (B := Tiny.Ordinary.bank)
    (g := key Reused.b (Tiny.Ordinary.ordinal r))
    (n := Tiny.Ordinary.fst r) (m := Tiny.Ordinary.snd r)
    Tiny.Ordinary.positive Tiny.Ordinary.certified (Bool.and_eq_true_iff.mp ht).2 hx (hc X hx) hg

theorem first0 : Covers actual (Relabeled.K0.rs.map position) :=
  fast (b := Relabeled.b) (xs := Relabeled.K0.rs)
    (done_all (b := Relabeled.b) (xs := Relabeled.K0.rs) certP00 Relabeled.K0.proven)

theorem first1 : Covers actual (Relabeled.K1.rs.map position) :=
  fast (b := Relabeled.b) (xs := Relabeled.K1.rs)
    (done_all (b := Relabeled.b) (xs := Relabeled.K1.rs) certP01 Relabeled.K1.proven)

theorem first2 : Covers actual (Relabeled.K2.rs.map position) :=
  fast (b := Relabeled.b) (xs := Relabeled.K2.rs)
    (done_all (b := Relabeled.b) (xs := Relabeled.K2.rs) certP02 Relabeled.K2.proven)

def positions :=
  Relabeled.K0.rs.map position ++ (Relabeled.K1.rs.map position ++
  (Relabeled.K2.rs.map position ++ (Reused.Costs.rs.map Tiny.Ordinary.ordinal ++
    Original.Base.rs.map Direct.pos)))

theorem union (hc : ∀ X, Competitive X → Cover.Constraints X) :
    Covers actual positions :=
  collect first0 (collect first1 (collect first2 (collect (trits hc)
    (direct (b := Original.b) (xs := Original.Base.rs) Original.Base.proven))))

theorem count : positions.length = 841 := by decide +kernel
theorem marks : allMarks actual positions = true := by decide +kernel

theorem complete (hc : ∀ X, Competitive X → Cover.Constraints X) : Complete actual :=
  indexed (union hc) marks

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready [actual] :=
  chunk (complete hc)

theorem discharge_with {bs : List Block} {xs : List ℕ} (hbs : Ready bs) (hxs : Done xs)
    (h : Remaining ([actual] ++ bs) (Tiny.Ordinary.keys ++ xs))
    (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge (join (ready hc) hbs) (together (Tiny.Ordinary.done hc) hxs) h hc

#print axioms count
#print axioms complete
#print axioms discharge_with
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryTail

