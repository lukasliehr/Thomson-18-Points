import CAP.Enum.ListSound
import Mathlib.Logic.Equiv.Defs

/-! Section 8. Decode all entries of each graph6 adjacency, verify the
permutation and sparse graph, and reconstruct the strong boxes at scale
10^9. Both endpoints are stored with a positive bias of 10^9. -/
namespace Thomson18.Queue
open CAP.Enum
noncomputable section

abbrev Vertex := Fin 18
def vertex (n : Nat) : Vertex := ⟨n % 18, Nat.mod_lt _ (by decide)⟩
def allV (test : Vertex → Bool) : Bool := allBelow (fun i => test (vertex i)) 18
theorem allV_sound {f : Vertex → Bool} (h : allV f = true) (i : Vertex) : f i = true := by
  simpa [vertex, Nat.mod_eq_of_lt i.isLt] using (allBelow_iff _ _).mp h i.val i.isLt

def allPairs (test : Vertex → Vertex → Bool) : Bool := allV fun i => allV (test i)
theorem allPairs_sound {f : Vertex → Vertex → Bool} (h : allPairs f = true)
    (i j : Vertex) : f i j = true := allV_sound (allV_sound h i) j

/-- The leading Q is fixed. The 26 symbols encode 156 bits in decreasing
order with the last three bits zero. -/
def upper (g i j : Nat) : Bool :=
  Nat.beq (Nat.land 1 (Nat.shiftRight g (155 - (i + j * (j - 1) / 2)))) 1

def edge (g : Nat) (i j : Vertex) : Bool :=
  if Nat.blt i.val j.val then upper g i.val j.val else
    Nat.blt j.val i.val && upper g j.val i.val

def digit (w : Nat) (i : Vertex) : Nat := Nat.land 31 (Nat.shiftRight w (5 * i.val))
def applyCode (w : Nat) (i : Vertex) : Vertex := vertex (digit w i)
structure Code where
  fwd : Nat
  rev : Nat

def Code.fn (p : Code) := applyCode p.fwd
def Code.valid (p : Code) : Bool :=
  allV fun i =>
    (Nat.blt (digit p.fwd i) 18 && Nat.blt (digit p.rev i) 18) &&
    ((applyCode p.rev (p.fn i) == i) && (p.fn (applyCode p.rev i) == i))

def Code.perm (p : Code) (h : p.valid = true) : Vertex ≃ Vertex where
  toFun := p.fn
  invFun := applyCode p.rev
  left_inv i := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (allV_sound h i)).2).1
  right_inv i := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (allV_sound h i)).2).2

inductive Route where
  | tree | direct | cut | common
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

structure Row where
  graph : Nat
  labels : Code
  adj : Nat
  sparse : Nat
  box : Nat
  route : Route

def neighbors (g : Nat) (i : Vertex) : Nat :=
  Nat.land 262143 (Nat.shiftRight g (18 * i.val))

def bits (n : Nat) (j : Nat) := Nat.land 1 (Nat.shiftRight n j)
def adjacent (g : Nat) (i j : Vertex) := Nat.beq (bits (neighbors g i) j.val) 1
def pop (m : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k r => Nat.add r (bits m k))
def common (g : Nat) (i j : Vertex) :=
  pop (Nat.land (neighbors g i) (neighbors g j)) 18

def pairNo (i j : Vertex) : Nat := i.val * (35 - i.val) / 2 + j.val - i.val - 1
def ends (box : Nat) (i j : Vertex) : Nat × Nat :=
  let m := Nat.shiftRight box (64 * pairNo i j)
  (Nat.land 4294967295 m, Nat.land 4294967295 (Nat.shiftRight m 32))

def lower (c : Nat) : Nat := (273800000000 * c) / (1000 + 744 * (c - 1))

def expected (link : Bool) (c : Nat) (z : Bool) : Nat × Nat :=
  if link then
    (if c == 0 then 1600000000 else if c == 1 then 1450000000 else 1370000000, 1744000000)
  else
    (lower c, if c == 0 then 820000000 else if c == 1 then 1250000000 else
      if z then 1370000000 else 1350000000)

def pairOK (r : Row) (i j : Vertex) : Bool :=
  let e := adjacent r.adj i j
  let c := common r.adj i j
  let z := Nat.ble 2 (common r.sparse i j)
  (e == edge r.graph (r.labels.fn i) (r.labels.fn j)) &&
  ((adjacent r.sparse i j == (e && Nat.ble c 1)) &&
  ((if e then Nat.ble c 2 else true) &&
    (if Nat.blt i.val j.val then ends r.box i j == expected e c z else true)))

def check (r : Row) : Bool :=
  r.labels.valid && ((allV fun i =>
    let n := pop (neighbors r.adj i) 18
    Nat.ble 4 n && Nat.ble n 6) && allPairs (pairOK r))

end
end Thomson18.Queue
