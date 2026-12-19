import T18.FamilyArithmeticKron

/-! Alternate checker for witnesses satisfying a single trace constraint.
All sign debits, threshold ranges, high bits, masks, data and trace corrections
are the same as in Kron. Only the repeated L1 check is replaced. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic.Trace
open CAP CAP.Enum Queue
open FactorReplay (biasedGram)
open Kron (expand encoded traces above charged vec)

def ok (c p : Nat) (v : Fin 6 → Nat) : Bool :=
  frcN (Core.debit v) fun d =>
  frcN (Nat.add p d) fun x =>
    let s := ones 64 192
    let flags := Nat.mul 9223372036854775808 s
    let adjusted := Nat.add (Core.word c v) (Nat.mul (Nat.sub 9223372036854775808 x) s)
    Nat.blt x 9223372036854775808 && Nat.beq (Nat.land adjusted flags) flags

def several (bits p a b c d e : Nat) : Bool :=
  allBelow (fun k =>
    if Nat.beq (Queue.bits bits k) 1 then ok k p (vec a b c d e) else true) 15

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

/-- 90 biased diagonal entries and a strict 30·2^30 trace threshold. -/
def small (t : Nat) := Nat.blt t 1578400481280

def body (m : Nat → Nat) (u a b c d e : Nat) :=
  frcN (traces a b c d e) fun t =>
    small t && (above (charged u) t && allPairs (pair m u a b c d e))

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

end Thomson18.Whole.Factor.FamilyArithmetic.Trace

