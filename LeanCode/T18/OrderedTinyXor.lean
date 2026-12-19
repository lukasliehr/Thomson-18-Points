import T18.OrderedTinyInputs

/-! Timing alternative for the correction lookup. A nonzero mismatch leaves
a bit at or above position 64. The sum checks this position once. -/
noncomputable section
namespace Thomson18.Tiny.Ordinary.Xor
open CAP CAP.Enum Whole
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 18000000

def validSlot (B : Bank) (V i : Nat) :=
  let old := slot 76 B.data i
  let nw := slot 84 V i
  Nat.beq (Nat.shiftRight nw 64)
    (if Nat.blt 0 old then Nat.add (Nat.shiftRight old 56) 1 else 0) &&
    Nat.beq (Nat.land nw 18446744073709551615) (Nat.land old 72057594037927935)

def agrees (B : Bank) (V : Nat) := allBelow (validSlot B V) B.size

def take (B : Bank) (V k : Nat) :=
  Nat.xor (slot 84 V (pos B k)) (Nat.shiftLeft (Nat.add k 1) 64)

def pull (B : Bank) (V C G i j : Nat) :=
  let u := Nat.sub (slot 19 C (Nat.add (Nat.mul 18 i) j)) 868
  let v := slot 10 G (Nat.add i (Nat.mul 19 j))
  frcN (Nat.add (Nat.mul 703 u) v) (take B V)

def cost (B : Bank) (V C G : Nat) :=
  FactorFast.addUp 18 fun j => FactorFast.addUp j fun i => pull B V C G i j

def small (t z : Nat) :=
  Nat.blt z 18446744073709551616 && Nat.ble (Nat.add 5512506027908707244
    (Nat.mul 274877906944 t)) (Nat.add z 133590662774784)

def fast (B : Bank) (V g n m : Nat) :=
  frcN (PriceMatrix.pricing g) fun C =>
  frcN (gram n 18) fun P =>
  frcN (gram m 9) fun Q =>
  frcN (Nat.add (Nat.mul P 19) Q) fun W =>
    small (Nat.add (trace P) (trace Q)) (cost B V C W)

end Thomson18.Tiny.Ordinary.Xor

