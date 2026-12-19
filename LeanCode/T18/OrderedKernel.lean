import T18.QueueKernel

/-! C11. A single involution generates the nontrivial stage stabilizer. -/
namespace Thomson18.Ordered
open CAP.Enum Queue
noncomputable section

abbrev Pair := Fin 153
def pair (n : Nat) : Pair := ⟨n % 153, Nat.mod_lt _ (by decide)⟩
def every (f : Pair → Bool) : Bool := allBelow (fun n => f (pair n)) 153

theorem every_sound {f : Pair → Bool} (h : every f = true) (i : Pair) : f i = true :=
  by simpa [pair, Nat.mod_eq_of_lt i.isLt] using (allBelow_iff _ _).mp h i.val i.isLt

def first : Nat := 0x107bdce735ad6b18c6316b5ad6b5294a529494a5294a528421084210839ce739ce739cc6318c6318c6314a5294a5294a52908421084210842106318c6318c6318c63108421084210842108410842108421084210842000000000000000000000
def second : Nat := 0x118c2307c60f7460f736307b9ac8c1ee6b17183dcd62d5183dcd62d498c1ee6b16a4a2307b9ac5a9283c60f7358b525073460f7358b52507316307b9ac5a928398a48c1ee6b16a4a0e62907183dcd62d4941cc520c5183dcd62d4941cc520c41
def ends (i : Pair) : Vertex × Vertex :=
  (vertex (Nat.land 31 (Nat.shiftRight first (5 * i.val))),
   vertex (Nat.land 31 (Nat.shiftRight second (5 * i.val))))

def pos (i j : Vertex) := pair (pairNo i j)
def lexOK : Bool :=
  every (fun p =>
    Nat.blt (ends p).1.val (ends p).2.val &&
    Nat.beq (pairNo (ends p).1 (ends p).2) p.val) &&
  allPairs fun i j =>
    if Nat.blt i.val j.val then ends (pos i j) == (i,j) else true

def entry (box : Nat) (p : Pair) : Nat × Nat :=
  let m := Nat.shiftRight box (64 * p.val)
  (Nat.land 4294967295 m, Nat.land 4294967295 (Nat.shiftRight m 32))

structure Move where
  labels : Code
  action : Nat

def Move.send (s : Move) (p : Pair) : Pair :=
  pair (Nat.land 255 (Nat.shiftRight s.action (8 * p.val)))

def imageOK (s : Move) (p : Pair) : Bool :=
  let i := s.labels.fn (ends p).1
  let j := s.labels.fn (ends p).2
  let e := ends (s.send p)
  (e == (i,j)) || (e == (j,i))

def Move.valid (s : Move) : Bool := s.labels.valid && every (imageOK s)
def stable (b : Nat) (s : Move) : Bool :=
  every fun p => entry b (s.send p) == entry b p

structure Direction where
  high : Bool
  center : Nat
  members : Nat

structure Cut where
  dir : Nat
  p : Pair
  width : Nat

structure Stage where
  start : Nat
  stop : Nat
  move : Move
  rows : List Cut

def Stage.partner (a : Stage) (c : Cut) := a.move.send c.p

theorem lex_checked : lexOK = true := by decide +kernel
end
end Thomson18.Ordered

