import T18.FactorKernel
import T18.PriceMatrixKernel

/-! Whole-graph sparse corrections. A table entry is a 56-bit biased price
and the complete key. A dictionary collision fails the score test. -/
noncomputable section
namespace Thomson18.Tiny
open CAP FactorFast

def dense (n r : Nat) :=
  let x := slot 180 n r
  Nat.add (Nat.land x (ones 10 18)) (Nat.land (Nat.shiftRight x 1) (ones 10 18))

def sparse (x : Nat) :=
  Nat.land (Nat.mul x (ones 180 18)) (Nat.mul (mask 10) (ones 190 18))

def gridOnes := Nat.mul (ones 10 18) (ones 190 18)

def product (x y : Nat) :=
  Nat.sub (Nat.add (Nat.mul x y) (Nat.mul 2 gridOnes))
    (Nat.add (Nat.mul x (ones 190 18)) (Nat.mul (ones 10 18) y))

def gram (n r : Nat) :=
  addUp r fun j => frcN (dense n j) fun x => product x (sparse x)

def trace (G : Nat) := addUp 18 fun i => slot 10 G (Nat.mul 20 i)

structure Bank where
  size : Nat
  shifts : Nat
  data : Nat

def pos (B : Bank) (k : Nat) :=
  Nat.mod (Nat.add k (slot 16 B.shifts (Nat.land k 255))) B.size

def bad := 0x1000000000000000000000000000

def read (B : Bank) (k : Nat) :=
  frcN (slot 76 B.data (pos B k)) fun entry =>
    if Nat.beq (Nat.shiftRight entry 56) k && Nat.blt 0 entry
    then Nat.land entry 72057594037927935 else bad

def price (B : Bank) (C G i j : Nat) :=
  let u := Nat.sub (slot 19 C (Nat.add (Nat.mul 18 i) j)) 868
  let v := slot 10 G (Nat.add i (Nat.mul 19 j))
  frcN (Nat.add (Nat.mul 703 u) v) (read B)

def values (B : Bank) (C G : Nat) :=
  addUp 18 fun j => addUp j fun i => price B C G i j

def accepted (t z : Nat) :=
  Nat.blt z bad && Nat.ble (Nat.add 5512506027908707244
    (Nat.mul 274877906944 t)) (Nat.add z 133590662774784)

def run (B : Bank) (g n m : Nat) :=
  frcN (PriceMatrix.pricing g) fun C =>
  frcN (gram n 18) fun P =>
  frcN (gram m 9) fun Q =>
  frcN (Nat.add (Nat.mul P 19) Q) fun W =>
    accepted (Nat.add (trace P) (trace Q)) (values B C W)

def index (u : Nat) :=
  u
end Thomson18.Tiny

