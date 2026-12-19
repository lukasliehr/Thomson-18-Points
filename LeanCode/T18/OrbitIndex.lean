import T18.OrbitArchive
import T18.PriceCore

/-! A compact structural check for many pruned C10 graphs. Only omitted
terminals have an eight-bit region index. Ordinary price certificates
can be supplied incrementally and are not loaded by this module. -/
noncomputable section
namespace Thomson18.OrbitCover
open _root_.Thomson18.Tree CAP Leaf
open Leaf.Run (Job selected)
set_option Elab.async false
set_option maxHeartbeats 500000

structure Certificate where
  job : Job
  action : Ordered.Move
  skipped : Skips
  count : Nat
  tape : Nat
  marks : Nat

namespace Certificate

def marker (c : Certificate) (j : Nat) := slot 8 c.marks j

def test (c : Certificate) (x j : Nat) :=
  let v := c.marker j
  if Nat.beq v 0 then true else
    Nat.ble v c.skipped.size && Nat.beq (c.skipped.box (Nat.sub v 1)) x

def trace (c : Certificate) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
    (fun _ next n t x j =>
      if Nat.beq n 1 then c.test x j else
        Nat.blt (cut t) 64 &&
        (next (leftSize t) (leftCode t) (Block.left x (axis t) (cut t)) j &&
         next (Nat.sub n (leftSize t)) (rightCode t)
           (Block.right x (axis t) (cut t)) (j + leftSize t)))

def Need (c : Certificate) (j : Nat) (b : Box) :=
  c.marker j = 0 → Ordered.D6.Numeric (selected c.job) b

def Prices (c : Certificate) := Leaves c.Need 101 c.count c.tape full 0

def priceCount (c : Certificate) :=
  PriceCore.sumN c.count (fun i => if Nat.beq (c.marker i) 0 then 1 else 0)

variable {c : Certificate} {x j n t d : ℕ} {b : Box}

theorem classified (h : c.test x j = true) (hx : Encodes x b) (hp : c.Need j b) :
    Charge (selected c.job) c.skipped.region j b := by
  by_cases e : Nat.beq (c.marker j) 0 = true
  · exact Or.inr (hp (Nat.beq_eq.mp e))
  · have hn : c.marker j ≠ 0 := fun h => e (Nat.beq_eq.mpr h)
    simp only [test,e,Bool.false_eq_true,if_false,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    exact Or.inl ⟨c.marker j - 1,by omega,h.2.symm ▸ hx⟩

theorem trace_sound (ht : c.trace d n t x j = true) (hx : Encodes x b)
    (hp : Leaves c.Need d n t b j) :
    Leaves (Charge (selected c.job) c.skipped.region) d n t b j := by
  induction d generalizing x j n t b
  · exact nomatch ht
  case succ d ih =>
    by_cases e : Nat.beq n 1 = true
    · simp only [trace,Leaves,if_pos e] at ht hp ⊢
      exact classified ht hx hp
    · simp only [trace,Leaves,if_neg e,Bool.and_eq_true,Nat.blt_eq] at ht hp ⊢
      exact ⟨ih ht.2.1 (Block.lower hx _ _ ht.1) hp.1,
             ih ht.2.2 (Block.upper hx _ _ ht.1) hp.2⟩

theorem resolves {r : Queue.Row} (hr : r ∈ Queue.records)
    (hg : Ordered.every (Leaf.Run.test c.job r) = true)
    (hs : stable c.job c.action = true) (ha : covers c.job c.action c.skipped = true)
    (hv : shape 101 c.count c.tape full = true)
    (ht : c.trace 101 c.count c.tape Block.initial 0 = true) (hp : c.Prices) :
    Resolves r.graph :=
  exclude_row hr hg hs ha (hit_batch hv (trace_sound ht Block.initial_ok hp))

#print axioms resolves
end Certificate
end Thomson18.OrbitCover
