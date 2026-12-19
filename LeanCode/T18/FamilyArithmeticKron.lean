import T18.FamilyArithmeticCore
/-! Natural-number execution for a shared, signed degree-five witness.
The 21 dense and strided rows are multiplied once, before the pair loop.
A direct slot equality check validates all 378 expanded signed entries. -/

noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic.Kron
open CAP CAP.Enum Queue
open FactorFast (addUp expand5)
open FactorReplay (biasedGram diag S6)

def expand (w : Nat) :=
  expand5 (Nat.xor w (Nat.mul 32768 (ones 16 378)))

def encoded (w n : Nat) :=
  allBelow (fun t =>
    Nat.beq (slot 16 w t)
      (Nat.mod (Nat.add (Nat.land (slot 40 n t) 65535) 32768) 65536)) 378

def vec (a b c d e : Nat) (k : Fin 6) : Nat :=
  match k.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => 17179869184

def several (bits p a b c d e : Nat) : Bool :=
  allBelow (fun k =>
    if Nat.beq (Queue.bits bits k) 1 then Core.ok k p (vec a b c d e) else true) 15

def evalAt (bits p a b c d e addr : Nat) :=
  frcN (slot 40 a addr) fun x =>
  frcN (slot 40 b addr) fun y =>
  frcN (slot 40 c addr) fun z =>
  frcN (slot 40 d addr) fun t =>
  frcN (slot 40 e addr) fun u =>
    several bits p x y z t u

def pair (m : Nat → Nat) (u a b c d e : Nat) (i j : Vertex) :=
  if i < j then
    frcN (m (pairNo i j)) fun bits =>
    frcN (slot 64 u (pairNo i j)) fun p =>
      evalAt bits p a b c d e (Nat.add i.val (Nat.mul 19 j.val))
  else true

def charged (u : Nat) :=
  addUp 18 fun i => addUp 18 fun j =>
    if Nat.blt i j then slot 64 u (pairNo (vertex i) (vertex j)) else 0

def traces (a b c d e : Nat) :=
  S6 (diag a) (diag b) (diag c) (diag d) (diag e) 0

def above (S T : Nat) :=
  Nat.blt (Nat.mul 120084467448 4398046511104)
    (Nat.mul (Nat.shiftRight
      (Nat.sub (Nat.add S 103762935414616227840)
        (Nat.add 705587960819390349312 (Nat.mul 67108864 T))) 14) 1000000000)

def body (m : Nat → Nat) (u a b c d e : Nat) :=
  above (charged u) (traces a b c d e) &&
    allPairs (pair m u a b c d e)

def matrix (m : Nat → Nat) (u n : Nat) :=
  frcN (biasedGram n 0 9) fun a =>
  frcN (biasedGram n 9 3) fun b =>
  frcN (biasedGram n 12 4) fun c =>
  frcN (biasedGram n 16 3) fun d =>
  frcN (biasedGram n 19 2) fun e =>
    body m u a b c d e

def passed (m : Nat → Nat) (w u : Nat) :=
  Nat.blt w (1 <<< 6048) &&
  frcN (expand w) fun n => encoded w n && matrix m u n

end Thomson18.Whole.Factor.FamilyArithmetic.Kron

