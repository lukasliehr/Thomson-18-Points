import T18.LeafLite

/-! Numerical and path checks in the same traversal of a small subtree.
There is no table of terminal boxes. The root of a group has one packed
box, children derive their own boxes from the cuts, and a skipped region
must match the certified orbit table. -/
noncomputable section
namespace Thomson18.StrongPrice
open CAP Leaf.Lite
set_option Elab.async false

structure Spec where
  types : Nat
  countSkipped : Nat
  boxes : Nat → Nat

def terminal (s : Spec) (x w : Nat) :=
  if Nat.blt w s.countSkipped then Nat.beq (s.boxes w) x
  else check 540 cat s.types x w

def legal (i k : Nat) := Nat.blt i 153 && Nat.blt k 64

def scan (s : Spec) (data : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ _ _ _ => false)
    (fun _ next n t x j =>
      if Nat.beq n 1 then terminal s x (slot 10048 data j) else
        legal (axis t) (cut t) &&
        (frcN (left x (axis t) (cut t)) (fun y =>
          next (leftSize t) (leftCode t) y j) &&
         frcN (right x (axis t) (cut t)) (fun y =>
          next (Nat.sub n (leftSize t)) (rightCode t) y (Nat.add j (leftSize t)))))

inductive Paid (s : Spec) : Nat → Prop
  | group {x n t data : Nat} (h : scan s data 32 n t x 0 = true) : Paid s x
  | fork {x i k : Nat} (h : legal i k = true)
      (l : Paid s (left x i k)) (r : Paid s (right x i k)) : Paid s x

end Thomson18.StrongPrice
