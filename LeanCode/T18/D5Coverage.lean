import T18.FactorCover
import T18.D5Kernel

/-! A union of valid chunks covers the matching tag slots of a block.
Positions are independent of the certificate order. -/
noncomputable section
namespace Thomson18.Whole.Factor.Direct
open CAP CAP.Enum
set_option Elab.async false

def flags (b : Block) : ℕ :=
  FactorReplay.collapse (b.tags ^^^ (10 * ones 12 b.n))

theorem flag_false (b : Block) (i : ℕ) (hi : i < b.n) (ht : tag b i = 10) :
    (flags b).testBit (12*i) = false :=
  let he : slot 12 b.tags i = 10 := by
    simpa only [slot,tag,show mask 12 = 4095 by decide,Nat.land_eq,Nat.and_comm] using ht
  FactorReplay.collapse_false _ _ fun j hj => by
    rw [Nat.testBit_xor, ← FactorReplay.bit_slot _ _ _ hj, ← FactorReplay.bit_slot _ _ _ hj, he,
      FactorReplay.ones_slot b.n 10 i (by decide) hi, Bool.xor_self]

def covers (b : Block) (xs : List ℕ) : Bool :=
  let O := ones 12 b.n
  Nat.beq ((flags b ||| FactorReplay.markers (xs.map pos)) &&& O) O

theorem covered {b : Block} {xs : List ℕ} (h : covers b xs = true)
    (i : ℕ) (hi : i < b.n) (ht : tag b i = 10) : i ∈ xs.map pos :=
  let hm : (ones 12 b.n).testBit (12*i) = true :=
    let he : slot 12 (ones 12 b.n) i = 1 := by
      simpa using FactorReplay.ones_slot b.n 1 i (by decide) hi
    by simpa only [he,zero_add,Nat.testBit_one_zero] using
      (FactorReplay.bit_slot (ones 12 b.n) i 0 (by decide)).symm
  let hh : ((flags b ||| FactorReplay.markers (xs.map pos)) &&& ones 12 b.n) =
      ones 12 b.n := Nat.beq_eq.mp h
  FactorReplay.marked i _ (by
    simpa only [Nat.testBit_or,Nat.testBit_and,flag_false b i hi ht,hm,
      Bool.false_or,Bool.and_true] using congrArg (fun n => Nat.testBit n (12*i)) hh)

#print axioms covered
end Thomson18.Whole.Factor.Direct
