import T18.OrderedFused
import T18.OrderedStreamSound
import T18.D5MiniFusedProof

/-! Transfer every fused admission, including the fallback on signed costs,
to the previously proved ordinary block reduction. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused
open CAP.Enum Queue
set_option Elab.async false
set_option maxHeartbeats 500000

theorem check_eq (s : Parameters) (m : Method) :
    check s m = OrdinaryBatch.check s m := by
  cases m with
  | direct => exact congrFun Direct.Mini.Fused.run_eq s.b
  | _ => rfl

theorem paid_eq {u : Packet} (h : Paid u) : OrdinaryBatch.Paid u := by
  refine ⟨h.1, ?_⟩
  intro a ha
  exact (congrArg (fun f => allList f a.rows) (check_eq u.parameters a.method)).symm.trans
    (h.2 a ha)

theorem full_eq {u : Packet} (h : Full u) : OrdinaryBatch.Full u := ⟨paid_eq h.1,h.2⟩

theorem complete (hc : ∀ X, Competitive X → Cover.Constraints X)
    {u : Packet} (hu : Full u) : Complete u.parameters.b :=
  OrdinaryBatch.complete hc (u := u) (full_eq hu)

theorem done (hc : ∀ X, Competitive X → Cover.Constraints X)
    {u : Packet} (hu : Paid u) : Done (keys u) :=
  OrdinaryBatch.done hc (u := u) (paid_eq hu)

theorem parts (hc : ∀ X, Competitive X → Cover.Constraints X)
    {us : List Packet} (hu : ∀ u ∈ us, Full u) :
    Ready (us.map (fun u => u.parameters.b)) :=
  OrdinaryBatch.parts hc (us := us) (fun u h => full_eq (hu u h))

theorem partials (hc : ∀ X, Competitive X → Cover.Constraints X)
    {us : List Packet} (hu : ∀ u ∈ us, Paid u) : Done (us.flatMap keys) :=
  OrdinaryBatch.partials hc (us := us) (fun u h => paid_eq (hu u h))

#print axioms check_eq
#print axioms complete
#print axioms parts
#print axioms partials
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused

