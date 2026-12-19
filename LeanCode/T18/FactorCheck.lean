import T18.FactorLibrary

/-! Complete unsigned arithmetic, from the graph6 key to the final score.
The only proposals are two bit matrices, 25 rows of 18 biased integers
and a row hint for every unordered pair. -/
noncomputable section
namespace Thomson18.FactorReplay
open Queue CAP CAP.Enum
open FactorFast (addUp)

def count (a : Nat) (i j : Vertex) : Nat :=
  frcN (Nat.land (neighbors a i) (neighbors a j)) fun u => pop u 18

def matrixOK (g a s : Nat) : Bool :=
  allPairs fun i j =>
    (adjacent a i j == edge g i j) &&
    (adjacent s i j == (adjacent a i j && Nat.ble (count a i j) 1))

def kind (e : Bool) (c z : Nat) : Nat :=
  if e then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 1 else 2)
  else if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4
  else if Nat.beq c 2 then (if Nat.ble 2 z then 7 else 5)
  else if Nat.beq c 3 && Nat.blt z 2 then 6 else 8

def family (a s : Nat) (i j : Vertex) :=
  kind (adjacent a i j) (count a i j) (count s i j)

def columns (t : Nat) : Nat → Nat
  | 0 => (library t).c0
  | 1 => (library t).c1
  | 2 => (library t).c2
  | 3 => (library t).c3
  | 4 => (library t).c4
  | 5 => (library t).c5
  | _ => (library t).c6

def address (i j : Vertex) := Nat.add i.val (Nat.mul 19 j.val)

def pair (a s hints g1 g2 g3 g4 g5 g6 : Nat) (i j : Vertex) : Nat :=
  frcN (family a s i j) fun t =>
    if Nat.blt t 8 then
      frcN (address i j) fun k =>
        value 224 (columns t)
          (slot 40 g1 k) (slot 40 g2 k) (slot 40 g3 k)
          (slot 40 g4 k) (slot 40 g5 k) (slot 40 g6 k)
          (slot 8 hints (pairNo i j))
    else bad

def sum (p : Vertex → Vertex → Nat) :=
  addUp 18 fun i => addUp 18 fun j => if Nat.blt i j then p (vertex i) (vertex j) else 0

def totalOK (z tr : Nat) : Bool :=
  Nat.blt z bad &&
    Nat.blt (Nat.mul 120084467448 4398046511104)
      (Nat.mul (Nat.shiftRight
        (Nat.sub (Nat.add z 124515522497539473408)
          (Nat.add 705587963447910334464 (Nat.mul 67108864 tr))) 14)
        1000000000)

def numerical (a s hints U : Nat) : Bool :=
  frcN (biasedGram U 0 9) fun g1 =>
  frcN (biasedGram U 9 3) fun g2 =>
  frcN (biasedGram U 12 4) fun g3 =>
  frcN (biasedGram U 16 3) fun g4 =>
  frcN (biasedGram U 19 2) fun g5 =>
  frcN (biasedGram U 21 4) fun g6 =>
    frcN (sum (pair a s hints g1 g2 g3 g4 g5 g6)) fun z =>
      totalOK z (S6 (diag g1) (diag g2) (diag g3) (diag g4) (diag g5) (diag g6))

def verify (g a s hints U : Nat) := matrixOK g a s && numerical a s hints U

end Thomson18.FactorReplay

