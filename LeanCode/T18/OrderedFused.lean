import T18.OrderedStream
import T18.D5MiniFused

/-! An alternate direct branch for future packed ordinary blocks.
All other routes, bank tests and position markers are shared. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused
open CAP.Enum
set_option Elab.async false

noncomputable def check (s : Parameters) : Method → Nat → Bool
  | .direct => Direct.Mini.Fused.run s.b
  | m => OrdinaryBatch.check s m

noncomputable def Checked (s : Parameters) (a : Batch) : Prop :=
  allList (check s a.method) a.rows = true

noncomputable def Paid (u : Packet) :=
  Passed u.parameters ∧ ∀ a ∈ u.batches, Checked u.parameters a

noncomputable def Full (u : Packet) :=
  Paid u ∧ marked u.parameters.b (ids u.batches) = true

theorem includeBatch {p : Parameters} {x : Batch} {ys : List Batch}
    (h : Checked p x) (k : ∀ a ∈ ys, Checked p a) :
    ∀ a ∈ x :: ys, Checked p a :=
  fun _ hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ h) (k _)

end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused

