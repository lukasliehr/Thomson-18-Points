import T18.OrbitCover
import T18.LeafRunner

/-! A clipped tree has either a price or a reference to an omitted
subtree at each terminal. The separation witness uses a single coordinate
for each pair of omitted subtrees. -/
noncomputable section
namespace Thomson18.OrbitCover
open CAP CAP.Enum Leaf
open _root_.Thomson18.Tree
open Ordered (Move)
open Leaf.Run (Job selected)
set_option maxHeartbeats 600000
set_option Elab.async false

structure Skips where
  size : Nat
  box : Nat → Nat
  split : Nat → Nat

def Skips.region (u : Skips) (b : Box) : Prop :=
  ∃ i, i < u.size ∧ Encodes (u.box i) b

def stable (z : Job) (s : Move) : Bool :=
  s.valid && Ordered.every fun p =>
    Nat.beq (slot 8 z.types (s.send p).val) (slot 8 z.types p.val)

def runs (z : Job) := Ordered.D6.realGrid (selected z)

theorem moves {z : Job} {s : Move} (h : stable z s = true) : Stable (runs z) [] full s :=
  let hw := Bool.and_eq_true_iff.mp h
  ⟨hw.1,fun i => by
    have e : slot 8 z.types (s.send i).val = slot 8 z.types i.val :=
      Nat.beq_eq.mp (Ordered.every_sound hw.2 i)
    funext k
    simp only [runs,Ordered.D6.realGrid,selected,e],
    fun _ => rfl,fun _ h => nomatch h⟩

def earlier (z : Job) (p : Pair) (i : Nat) (q : Pair) (j : Nat) :=
  Nat.blt i 32 && decide (selected z p i ≤ selected z q j)

theorem earlier_sound {z : Job} {p q : Pair} {i j : Nat}
    (h : earlier z p i q j = true) : i < 32 ∧ runs z p i ≤ runs z q j :=
  let hh := Bool.and_eq_true_iff.mp h
  have hle : selected z p i ≤ selected z q j := of_decide_eq_true hh.2
  ⟨Nat.blt_eq.mp hh.1, div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num)⟩

def separate (z : Job) (s : Move) (u : Skips) (i j : Nat) :=
  let p := Ordered.pair (slot 8 (u.split i) j)
  let q := s.send p
  let a := bounds (u.box i) q.val
  let b := bounds (u.box j) p.val
  earlier z q a.2 p b.1 || earlier z p b.2 q a.1

def covers (z : Job) (s : Move) (u : Skips) :=
  allBelow (fun i => allBelow (separate z s u i) u.size) u.size

theorem covered {z : Job} {s : Move} {u : Skips} (h : covers z s u = true) :
    Safe (runs z) s u.region := by
  rintro b ⟨i,hi,hb⟩ c ⟨j,hj,hc⟩
  let p := Ordered.pair (slot 8 (u.split i) j)
  have ok := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp h i hi) j hj
  refine ⟨p,?_⟩
  rw [hb (s.send p),hc p]
  exact (Bool.or_eq_true_iff.mp ok).imp earlier_sound earlier_sound

def atLeaf (z : Job) (u : Skips) (i : Nat) : Bool :=
  let w := z.w i
  if Nat.blt w u.size then Nat.beq (u.box w) (z.pb i)
  else Leaf.Run.tested z i

def Paid (z : Job) (u : Skips) (n : Nat) := ∀ j, j < n → atLeaf z u j = true

theorem step {z : Job} {u : Skips} {m n : Nat}
    (h : Paid z u m) (e : allBelow (fun j => atLeaf z u (m+j)) n = true) :
    Paid z u (m+n) :=
  fun j hj => if hm : j < m then h j hm else
    by simpa only [Nat.add_sub_of_le (le_of_not_gt hm)] using
      (allBelow_iff _ _).mp e (j-m) (by omega)

theorem to_charge {z : Job} {u : Skips} {n : Nat}
    (h : Paid z u n) (i : Nat) (hi : i < n) (b : Box) (hb : Encodes (z.pb i) b) :
    Charge (selected z) u.region i b := by
  have he := h i hi
  by_cases hw : Nat.blt (z.w i) u.size = true
  · simp only [atLeaf,hw,if_true] at he
    exact Or.inl ⟨z.w i,Nat.blt_eq.mp hw,(Nat.beq_eq.mp he).symm ▸ hb⟩
  · simp only [atLeaf,hw,Bool.false_eq_true,if_false] at he
    exact Or.inr (Layout.thirty.check_sound (entries := 540) (cat := Shared.cat)
      (types := z.types) (pb := z.pb i) (w := z.w i) (g := selected z)
      (fun p => Shared.cells (slot 8 z.types p.val)) hb he)

theorem hits {z : Job} {u : Skips} {n t : Nat}
    (hs : shape 101 n t full = true)
    (ha : Block.audit z.pb n 101 n t Block.initial 0 = true) (hp : Paid z u n) :
    Hits (runs z) u.region full :=
  hit_batch hs (Block.audit_sound (P := Charge (selected z) u.region)
    (to_charge hp) ha Block.initial_ok)

def Resolves (g : Nat) : Prop :=
  ∀ r ∈ Queue.records, r.graph = g →
    ∀ Y, Admissible Y → Queue.Fits r.box Y → U < energy Y

theorem exclude_row {z : Job} {u : Skips} {s : Move} {r : Queue.Row}
    (hr : r ∈ Queue.records) (hg : Ordered.every (Leaf.Run.test z r) = true)
    (hs : stable z s = true) (hd : covers z s u = true) (hp : Hits (runs z) u.region full) :
    Resolves r.graph := by
  intro y hy he X ha hx
  have hn : (Queue.records.map Queue.Row.graph).Nodup :=
    Queue.partition.1.symm ▸ Queue.partition.2.2.1
  have eq : y = r := List.inj_on_of_nodup_map hn hy hr he
  subst y
  have hf := Strong.to_full hr ha hx
  rw [← Strong.grid_eq hr] at hf
  have hx' : Contains (runs z) (chord (X ∘ (Queue.perm hr).symm)) full :=
    fun p => by
      have h0 := Leaf.Run.grid hr hg p 0 (by decide)
      have h1 := Leaf.Run.grid hr hg p 32 (by decide)
      simpa only [runs,Ordered.D6.realGrid,full,h0,h1] using hf p
  exact (exclude (moves hs) (covered hd) hp (perm_adm ha _) hx').trans_eq
    (perm_energy X (Queue.perm hr).symm)

#print axioms exclude_row
end Thomson18.OrbitCover
