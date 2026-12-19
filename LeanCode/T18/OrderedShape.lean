import T18.OrderedKernel
import T18.TreeKernel

/-! A 32-bit word records an 8-bit pair, a 5-bit grid index, a common side,
a motion bit and a 17-bit left subtree size. There are no empty branches.
Explicit top forks keep individual numeral literals short. -/
namespace Thomson18.Ordered
noncomputable section
open CAP.Enum
namespace Replay
abbrev Box := Tree.Box

def axis (t : Nat) := Nat.land 255 t
def index (t : Nat) := Nat.land 31 (Nat.shiftRight t 8)
def side (t : Nat) := Nat.beq 8192 (Nat.land 8192 t)
def motion (t : Nat) := Nat.beq 16384 (Nat.land 16384 t)
def size (t : Nat) := Nat.land 131071 (Nat.shiftRight t 15)
def left (t : Nat) :=
  Nat.land (Nat.shiftRight t 32) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 (Nat.sub (size t) 1))) 1)
def right (t : Nat) := Nat.shiftRight t (Nat.mul 32 (size t))

def atBoth (t : Nat) (h : Bool) := motion t && (h == side t)
def child (m : Move) (t : Nat) (h : Bool) (b : Box) : Box :=
  let k := index t
  let j := axis t
  let a := if h then Tree.above b j k else Tree.below b j k
  if atBoth t h then
    let u := (m.send (pair j)).val
    if h then Tree.above a u k else Tree.below a u k
  else a

def movable (m : Move) (b : Box) : Bool :=
  every fun p => b (m.send p).val == b p.val

def allowed (m : Move) (sym : Bool) (t : Nat) (b : Box) :=
  !motion t || (sym && movable m b)

def interior (i k : Nat) (b : Box) :=
  Nat.blt i 153 && (Nat.blt (b i).1 k && Nat.blt k (b i).2)

def shape (m : Move) (sym : Bool) : Nat → Nat → Nat → Box → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Box → Bool) (fun _ _ _ => false)
    (fun _ recu n t b =>
      if Nat.beq n 1 then Nat.beq t 0 else
        (interior (axis t) (index t) b && allowed m sym t b) &&
        ((Nat.blt 0 (size t) && Nat.blt (size t) n) &&
        (recu (size t) (left t) (child m t false b) &&
         recu (Nat.sub n (size t)) (right t) (child m t true b))))

inductive Node where
  | atom (n t : Nat)
  | fork (i k : Nat) (low high : Node)

def Node.leaves : Node → Nat :=
  Node.rec (motive := fun _ => Nat) (fun n _ => n) (fun _ _ _ _ l r => Nat.add l r)

def replay (m : Move) (sym : Bool) : Node → Box → Bool :=
  Node.rec (motive := fun _ => Box → Bool) (fun n t => shape m sym 96 n t)
    (fun i k _ _ l r b => interior i k b &&
      (l (Tree.below b i k) && r (Tree.above b i k)))

structure Job where
  a : Stage
  c : Cut
  tree : Node

def fits (j : Job) : Bool :=
  replay j.a.move (j.a.partner j.c == j.c.p) j.tree Tree.full

end Replay
end
end Thomson18.Ordered

