import T18.PermVector
import T18.DrawingEmbedSwitch
import T18.PriceDecode

/-! The same verified switch permutation acts on both indices. -/

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector
open Thomson18.Generation.Packed

private theorem routed : ∀ l r a, route l r a = Switch.route l r a
  | [],_,_ => rfl
  | d::l,r,a => routed l (Nat.shiftRight r 17) (stage a d (Nat.land 131071 r))

private theorem observe (g : ℕ) (i j : Label) :
    (PriceMatrix.graph g).testBit (18*i.val+j.val) = Queue.edge g i j :=
  (Wires.neighbor_bit (Wires.run Wires.code g) i j).symm.trans (Wires.unpacked g i j)

theorem relabel {g k r : ℕ} (h : wires g k r = true) {X : Configuration}
    (hg : Queue.Realizes X g) : ∃ σ : Equiv.Perm Label, Queue.Realizes (X ∘ σ) k :=
  have ⟨valid,eq⟩ := Bool.and_eq_true_iff.mp h
  have ⟨σ,act⟩ := Switch.route_perm switches r (PriceMatrix.graph g) valid
  have out := (Nat.beq_eq.mp eq).symm.trans (routed switches r (PriceMatrix.graph g))
  ⟨σ,fun i j =>
    have step := congrArg (fun a : ℕ => a.testBit (18*i.val+j.val)) out
    have edge := (observe k i j).symm.trans (step.trans ((act i j).trans (observe g (σ i) (σ j))))
    (iff_of_eq (congrArg (· = true) edge)).trans
      ((hg (σ i) (σ j)).trans (and_congr (not_congr σ.injective.eq_iff) Iff.rfl))⟩

#print axioms relabel
end Thomson18.Whole.Factor.Permute.Vector

