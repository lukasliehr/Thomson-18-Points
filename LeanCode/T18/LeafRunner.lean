import T18.LeafPilot
import T18.LeafShared
import T18.LeafBlock

/-! Shared graph runner for arbitrary compact six-degree trees.
Six entries reuse the checked tables of the first pilot. The remaining
two are the additional strong-domain types. A plan can be replaced without regenerating these tables. -/
noncomputable section
namespace Thomson18.Leaf.Run
open CAP Ordered
open _root_.Thomson18.Tree (Box)
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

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

def endpoint (r : Queue.Row) (p : Pair) :=
  let σ := Queue.applyCode r.labels.rev
  Strong.rowInterval r (σ (ends p).1) (σ (ends p).2)

def test (z : Job) (r : Queue.Row) (p : Pair) : Bool :=
  let u := endpoint r p
  let v := slot 8 z.types p.val
  decide (Shared.cuts v 0 = 32 * (floorD u.2 : ℤ)) &&
  decide (Shared.cuts v 32 = 32 * ((floorD u.1:ℤ)+1))

theorem grid {z : Job} {r : Queue.Row} (hr : r ∈ Queue.records)
    (hc : Ordered.every (test z r) = true) (p : Pair) (k : Nat) (hk : k ≤ 32) :
    selected z p k = Strong.integerGrid hr p k :=
  let v := slot 8 z.types p.val
  let u := endpoint r p
  let testp := Bool.and_eq_true_iff.mp (Ordered.every_sound hc p)
  have lo : Shared.cuts v 0 = 32 * (floorD u.2 : ℤ) := of_decide_eq_true testp.1
  have hi : Shared.cuts v 32 = 32 * ((floorD u.1:ℤ)+1) := of_decide_eq_true testp.2
  show Shared.cuts v k = (((32-k : Nat):ℤ) * floorD u.2 +
     (k:ℤ) * ((floorD u.1:ℤ)+1)) from by
    rw [Nat.cast_sub hk]
    exact mul_left_cancel₀ (show (32:ℤ) ≠ 0 by decide)
      (by rw [Shared.affine v k,lo,hi]; push_cast; ring)

theorem validated {z : Job} {r : Queue.Row} (hr : r ∈ Queue.records)
    {n t : Nat}
    (hc : Ordered.every (test z r) = true)
    (hshape : Block.audit z.pb n 101 n t Block.initial 0 = true)
    (hprice : Range z n) :
    Strong.Arithmetic (Strong.integerGrid hr) (.batch n t) Tree.full 0 :=
  Block.audit_sound
    (P := fun _ b => Ordered.D6.Numeric (Strong.integerGrid hr) b)
    (fun j hj b hb => Pilot.transport (grid hr hc)
      (Layout.thirty.check_sound (entries := 540) (cat := Shared.cat) (types := z.types)
        (pb := z.pb j) (w := z.w j) (g := selected z)
        (fun p => Shared.cells (slot 8 z.types p.val)) hb (hprice j hj)))
    hshape Block.initial_ok

def KeyProved (key : Nat) : Prop :=
  ∀ r : Queue.Row, ∀ hr : r ∈ Queue.records, ∀ s ∈ Compact.plans,
    s.1 = r.graph → r.graph = key → Strong.Arithmetic (Strong.integerGrid hr) s.2 Tree.full 0

theorem close {r : Queue.Row} {key : Nat} {t : Strong.Plan}
    (hr : r ∈ Queue.records) (hk : r.graph = key)
    (ht : ∀ p : Strong.Plan, Compact.choose key p = t)
    (h : Strong.Arithmetic (Strong.integerGrid hr) t Tree.full 0) :
    KeyProved key :=
  fun y hy s hs he hg =>
    have hn : (Queue.records.map Queue.Row.graph).Nodup :=
      Queue.partition.1.symm ▸ Queue.partition.2.2.1
    have hr' : y = r := List.inj_on_of_nodup_map hn hy hr (hg.trans hk.symm)
    have eq : Strong.integerGrid hy = Strong.integerGrid hr := by cases hr'; rfl
    have hplan : s.2 = t :=
      let ⟨z,_,hz⟩ := List.mem_map.mp (show s ∈ Compact.plans from hs)
      have e : z.1 = key := (congrArg Prod.fst hz).trans (he.trans hg)
      (congrArg Prod.snd hz).symm.trans <|
        (congrArg (fun k => Compact.choose k z.2) e).trans (ht z.2)
    by rw [hplan, eq]; exact h

def Covered (keys : List Nat) := ∀ k ∈ keys, KeyProved k
def Remaining (keys : List Nat) : Prop :=
  ∀ r : Queue.Row, ∀ hr : r ∈ Queue.records, ∀ s ∈ Compact.plans,
    s.1 = r.graph → r.graph ∉ keys → Strong.Arithmetic (Strong.integerGrid hr) s.2 Tree.full 0

theorem cons {k : Nat} {keys : List Nat} (hk : KeyProved k) (hs : Covered keys) :
    Covered (k :: keys) :=
  fun j hj => (List.mem_cons.mp hj).elim (fun e => e.symm ▸ hk) (hs j)

theorem finish {keys : List Nat} (h : Covered keys) (rest : Remaining keys) :
    Compact.IntegerPrices :=
  fun r hr s hs he =>
    if hk : r.graph ∈ keys then h _ hk r hr s hs he rfl else rest r hr s hs he hk

end Thomson18.Leaf.Run

