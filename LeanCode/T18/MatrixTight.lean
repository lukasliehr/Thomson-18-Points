import T18.MatrixArithmetic

/-! # Strictly narrower target and two-sided diagonal check

The main matrix comparison only needs the lower bound for diagonal residuals.
Here we additionally check both bounds for the paper's scale-23 witness.
-/
namespace Thomson18.LocalMatrix
open CAP
noncomputable section

def tight (r c : Nat) : Ball := ((target r c).1, 25165824, true)

def tightOk (r c : Nat) : Bool :=
  contain (value r c) (tight r c) &&
  (Nat.beq r c || Nat.beq (Nat.mod (raw r c) 2) 0)

def sqSlot (i k : Nat) : Nat :=
  let n := slot 72 cols (Nat.add (offset k) (Nat.sub i k))
  let a := Nat.add (Nat.sub n 536870912) (Nat.sub 536870912 n)
  Nat.mul a a

def sumSlots (i : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k s => Nat.add s (sqSlot i k))

def diagOk (i : Nat) : Bool :=
  let a := Nat.mul 33554432 (packedEntry i i)
  let b := Nat.add (sumSlots i (Nat.succ i)) (Nat.mul 33554432 (Nat.add 34359738368 671))
  Nat.ble a (Nat.add b 402653184) && Nat.ble b (Nat.add a 402653184)

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
theorem tight_check : grid tightOk 54 = true := by decide +kernel
theorem diag_check : every diagOk 54 = true := by decide +kernel

end
end Thomson18.LocalMatrix

