import CAP.Core.Force
import T18.QueueKernel

/-! A bit permutation is compiled into masked shifts. Trace a single
output bit back to all contributing source bits to check the program
once for every possible input. -/
noncomputable section
namespace Thomson18.Wires
open CAP Queue

structure Move where
  l : Nat
  r : Nat
  mask : Nat

abbrev Layer := List Move
abbrev Code := List Layer

def part (m : Move) (x : Nat) :=
  Nat.land (Nat.shiftRight (Nat.shiftLeft x m.l) m.r) m.mask

def layer (s : Layer) (x : Nat) :=
  List.rec (motive := fun _ => Nat) 0 (fun m _ y => Nat.lor (part m x) y) s

def run : Code → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) id
    (fun s _ f x => frcN (layer s x) f)

def picks (s : Layer) (k : Nat) : List Nat :=
  s.filterMap fun m =>
    if m.mask.testBit k && decide (m.r + k ≥ m.l) then some (m.r+k-m.l) else none

def trace : Code → Nat → List Nat
  | [], k => [k]
  | s :: ss, k => (trace ss k).flatMap (picks s)

theorem part_spec (m : Move) (x k : Nat) :
    (part m x).testBit k = ((m.mask.testBit k && decide (m.r + k ≥ m.l)) &&
        x.testBit (m.r+k-m.l)) := by
  simp only [part,Nat.land_eq,Nat.shiftRight_eq',Nat.shiftLeft_eq',Nat.testBit_and,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Bool.and_left_comm,Bool.and_assoc,Bool.and_comm]

theorem layer_spec (s : Layer) (x k : Nat) :
    (layer s x).testBit k = (picks s k).any (x.testBit ·) := by
  induction s with
  | nil => simp [layer,picks]
  | cons m ms ih =>
    change (part m x ||| layer ms x).testBit k = _
    cases h : (m.mask.testBit k && decide (m.r + k ≥ m.l)) <;>
      simp only [Nat.testBit_or, part_spec, ih, picks, List.filterMap_cons, h,
        Bool.false_and,Bool.true_and,Bool.false_or, Bool.false_eq_true,
        if_true,if_false,List.any_cons]

theorem force (x : Nat) (f : Nat → Nat) : frcN x f = f x := rfl

theorem semantics (c : Code) (x k : Nat) :
    (run c x).testBit k = (trace c k).any (x.testBit ·) := by
  induction c generalizing x with
  | nil => simp [run,trace]
  | cons s ss ih =>
    change (frcN (layer s x) (run ss)).testBit k = _
    simp only [force,ih,layer_spec,trace,List.any_flatMap]

end Thomson18.Wires
