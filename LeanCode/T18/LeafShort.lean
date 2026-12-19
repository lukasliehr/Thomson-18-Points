import T18.LeafPilotGrid
import T18.LeafProfile
import T18.LeafBlock
import T18.LeafShared
import T18.ShortFirst

/-! A batch of ordinary record proofs. Each witness carries complete
adjacency and sparse adjacency words, the 8-bit type for each pair,
and a sequence of packed boxes and price witnesses. -/
namespace Thomson18.Leaf.Short
noncomputable section
open CAP Finset
open _root_.Thomson18.Tree
set_option maxHeartbeats 800000

namespace Run
structure Job where
  types : Nat
  boxes : Nat → Nat
  data : Nat → Nat

def Job.pb (z : Job) (i : Nat) := slot 1836 (z.boxes (i/8)) (i%8)
def Job.w (z : Job) (i : Nat) := slot 10048 (z.data (i/8)) (i%8)

def tested (z : Job) (j : Nat) :=
  Layout.thirty.check 540 Shared.cat z.types (z.pb j) (z.w j)

def Range (z : Job) (n : Nat) : Prop := ∀ j, j < n → tested z j = true

theorem start (z : Job) : Range z 0 := fun _ h => (Nat.not_lt_zero _ h).elim

theorem step {z : Job} {m n : Nat} (left : Range z m)
    (right : Enum.allBelow (fun j => tested z (m+j)) n = true) : Range z (m+n) :=
  fun j hj =>
    if h : j < m then left j h else
      have h' := (Enum.allBelow_iff _ _).mp right (j-m) (by omega)
      by simpa only [Nat.add_sub_of_le (le_of_not_gt h)] using h'

def selected (z : Job) : Ordered.D6.Grid := fun p => Shared.cuts (slot 8 z.types p.val)


end Run

structure Record where
  key : Nat
  adj : Nat
  thin : Nat
  n : Nat
  t : Nat
  job : Run.Job

def adjTest (r : Record) (i j : Label) :=
  let e := Queue.adjacent r.adj i j
  let c := Queue.common r.adj i j
  (e == Queue.edge r.key i j) &&
    (Queue.adjacent r.thin i j == (e && Nat.ble c 1))

def floors (r : Record) (i j : Label) : Nat × Nat :=
  let c := Queue.common r.adj i j
  if Queue.adjacent r.adj i j then (edgeD .strong c,715541752)
  else (commonD c,nonedgeD .strong c (Queue.common r.thin i j))

def slotTest (r : Record) (p : Pair) : Bool :=
  let u := floors r (Ordered.ends p).1 (Ordered.ends p).2
  let v := slot 8 r.job.types p.val
  decide (Shared.cuts v 0 = 32 * (u.2 : ℤ)) &&
  decide (Shared.cuts v 32 = 32 * ((u.1 : ℤ) + 1))

def ready (r : Record) : Bool :=
  Queue.allPairs (adjTest r) && Ordered.every (slotTest r) &&
    Block.audit r.job.pb r.n 96 r.n r.t Block.initial 0

def agrees (r : Record) (s : Ticket) : Bool :=
  (Nat.beq s.target r.key && Nat.beq s.source r.key) &&
    ((s.family == Family.strong) && (Nat.beq s.leaves r.n && Nat.beq s.tree r.t))

variable {r : Record} {s : Ticket}

theorem names (h : agrees r s = true) :
    s.target = r.key ∧ s.source = r.key ∧ s.family = .strong ∧
    s.leaves = r.n ∧ s.tree = r.t :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  let ⟨ht,hs⟩ := Bool.and_eq_true_iff.mp h1
  let ⟨hf,hn⟩ := Bool.and_eq_true_iff.mp h2
  let ⟨hc,hw⟩ := Bool.and_eq_true_iff.mp hn
  ⟨Nat.beq_eq.mp ht,Nat.beq_eq.mp hs,eq_of_beq hf,Nat.beq_eq.mp hc,Nat.beq_eq.mp hw⟩

theorem edge_ok (h : Queue.allPairs (adjTest r) = true) (i j : Label) :
    Queue.adjacent r.adj i j = Queue.edge r.key i j :=
  eq_of_beq (Bool.and_eq_true_iff.mp (Queue.allPairs_sound h i j)).1

theorem common_ok (h : Queue.allPairs (adjTest r) = true) (i j : Label) :
    Queue.common r.adj i j = (commonSet r.key i j).card :=
  (Queue.common_card _ _ _).trans (by simp only [commonSet, edge_ok h])

theorem sparse_ok (h : Queue.allPairs (adjTest r) = true) (i j : Label) :
    Queue.adjacent r.thin i j = true ↔ Tree.sparse r.key i j :=
  have e : Queue.adjacent r.thin i j =
      (Queue.adjacent r.adj i j && Nat.ble (Queue.common r.adj i j) 1) :=
    eq_of_beq (Bool.and_eq_true_iff.mp (Queue.allPairs_sound h i j)).2
  by rw [e,edge_ok h,common_ok h,Bool.and_eq_true_iff,Nat.ble_eq,Tree.sparse]

theorem thin_ok (h : Queue.allPairs (adjTest r) = true) (i j : Label) :
    Queue.common r.thin i j = (sparseSet r.key i j).card :=
  (Queue.common_card _ _ _).trans <| congrArg Finset.card <|
    Finset.ext fun k => by simp only [sparseSet,mem_filter,sparse_ok h]

theorem floor_eq (h : Queue.allPairs (adjTest r) = true)
    (he : agrees r s = true) (i j : Label) :
    Tree.floors s i j = floors r i j := by
  simp only [Tree.floors,floors,(names he).2.1,(names he).2.2.1,
    edge_ok h,common_ok h,thin_ok h]

theorem grid_ok (h : Queue.allPairs (adjTest r) = true)
    (hc : Ordered.every (slotTest r) = true) (he : agrees r s = true)
    (p : Pair) (k : Nat) (_hk : k ≤ 32) :
    Run.selected r.job p k = intGrid s p k :=
  let v := slot 8 r.job.types p.val
  let u := floors r (Ordered.ends p).1 (Ordered.ends p).2
  let testp := Bool.and_eq_true_iff.mp (Ordered.every_sound hc p)
  have lo : Shared.cuts v 0 = 32 * (u.2 : ℤ) := of_decide_eq_true testp.1
  have hi : Shared.cuts v 32 = 32 * ((u.1:ℤ)+1) := of_decide_eq_true testp.2
  by
    simp only [intGrid,floor_eq h he]
    exact mul_left_cancel₀ (show (32:ℤ) ≠ 0 by decide)
      (show 32 * Shared.cuts v k = 32 * ((32 - (k:ℤ))*u.2+k*((u.1:ℤ)+1)) from
        by rw [Shared.affine v k,lo,hi]; ring)

def Accepted (r : Record) := ready r = true ∧ Run.Range r.job r.n

theorem proved (h : Accepted r) (he : agrees r s = true) : Faster.Numeric s :=
  let ⟨h0,shape⟩ := Bool.and_eq_true_iff.mp h.1
  let ⟨ha,hg⟩ := Bool.and_eq_true_iff.mp h0
  have hw := Block.audit_sound
    (P := fun _ b => Ordered.D6.Numeric (intGrid s) b)
    (fun j hj _ hb => Pilot.transport (grid_ok ha hg he)
      (Layout.thirty.check_sound (entries := 540) (cat := Shared.cat) (types := r.job.types)
        (pb := r.job.pb j) (w := r.job.w j) (g := Run.selected r.job)
        (fun p => Shared.cells (slot 8 r.job.types p.val)) hb (h.2 j hj)))
    shape Block.initial_ok
  by simpa only [Faster.Numeric,(names he).2.2.2.1,(names he).2.2.2.2] using hw

end
end Thomson18.Leaf.Short

