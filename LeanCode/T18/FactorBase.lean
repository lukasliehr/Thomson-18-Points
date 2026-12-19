import T18.FactorKernel
import T18.QueueKernel
import T18.OrderedRowsKernel

/-!
C08 integer-only replay. The degree-six checker consumes expanded Gram rows.
The expansion is an arbitrary witness, so no property of the expansion
algorithm is assumed. All coefficients, signs, classes and rows are checked.
-/
noncomputable section
namespace Thomson18.FactorReplay
open CAP FactorFast

def dense (n j : Nat) :=
  Nat.land (slot 720 n j) (Nat.mul 65535 (ones 40 18))

def sparse (x : Nat) :=
  Nat.land (Nat.mul x (ones 720 18)) (Nat.mul (mask 40) (ones 760 18))

def gridOnes := Nat.mul (ones 40 18) (ones 760 18)

def product (x y : Nat) :=
  Nat.sub (Nat.add (Nat.mul x y) (Nat.mul 2147483648 gridOnes))
    (Nat.mul 32768 (Nat.add (Nat.mul x (ones 760 18)) (Nat.mul (ones 40 18) y)))

def biasedGram (n start r : Nat) :=
  Nat.add (Nat.mul (Nat.sub 17179869184 (Nat.mul 1073741824 r)) gridOnes)
    (addUp r fun j => frcN (dense n (Nat.add start j)) fun x => product x (sparse x))

def diag (G : Nat) := addUp 18 fun i => slot 40 G (Nat.mul 20 i)

def bad := 5192296858534827628530496329220096

def neg (a : Nat) := Nat.sub 17179869184 a

def S6 (a b c d e f : Nat) :=
  Nat.add (Nat.add (Nat.add a b) (Nat.add c d)) (Nat.add e f)

def loss (a b c d e f : Nat) := S6 (neg a) (neg b) (neg c) (neg d) (neg e) (neg f)

def combine (m : Nat) (cols : Nat → Nat) (a b c d e f : Nat) :=
  let s := ones 64 m
  let all := S6 a b c d e f
  let allC := S6 (cols 1) (cols 2) (cols 3) (cols 4) (cols 5) (cols 6)
  let pos := Nat.add
    (Nat.add (Nat.mul 31993571752840003584 s) (Nat.mul 1073741824 (cols 0)))
    (S6 (Nat.mul a (cols 1)) (Nat.mul b (cols 2)) (Nat.mul c (cols 3))
      (Nat.mul d (cols 4)) (Nat.mul e (cols 5)) (Nat.mul f (cols 6)))
  Nat.sub pos (Nat.add (Nat.mul 17179869184 allC) (Nat.mul (Nat.mul 268435456 all) s))

def bound (m A hint debit : Nat) :=
  frcN (slot 64 A hint) fun x =>
    let s := ones 64 m
    let flags := Nat.mul 9223372036854775808 s
    let shifted := Nat.add A (Nat.mul (Nat.sub 9223372036854775808 x) s)
    if Nat.blt hint m && Nat.blt x 9223372036854775808 &&
        Nat.beq (Nat.land shifted flags) flags
    then Nat.sub (Nat.add x 17179869184) debit else bad

def value (m : Nat) (cols : Nat → Nat) (a b c d e f hint : Nat) :=
  frcN (loss a b c d e f) fun debit =>
    if Nat.blt (Nat.add (S6 a b c d e f) (Nat.mul 2 debit)) 119185342464 then
      bound m (combine m cols a b c d e f) hint debit
    else bad
end Thomson18.FactorReplay

