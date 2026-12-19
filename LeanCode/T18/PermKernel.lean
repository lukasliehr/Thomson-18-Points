import T18.FamilyArithmeticKron
import T18.FamilyKernel
import T18.FactorCheck
import CAP.Enum.ListSound

/-! Per-class prices, paid once for a fixed witness. Each graph supplies
only a permutation and its original census position. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute
open CAP CAP.Enum Queue FamilyArithmetic
open FactorReplay (biasedGram)

def bank (B : Nat → Nat) (a b c d e : Nat) :=
  allBelow (fun z =>
    allPairs (Kron.pair (fun _ => Nat.shiftLeft 1 z) (B z) a b c d e)) 15

def valid (B : Nat → Nat) (w : Nat) :=
  frcN (Kron.expand w) fun n =>
  frcN (biasedGram n 0 9) fun a =>
  frcN (biasedGram n 9 3) fun b =>
  frcN (biasedGram n 12 4) fun c =>
  frcN (biasedGram n 16 3) fun d =>
  frcN (biasedGram n 19 2) fun e =>
    bank B a b c d e

def tr (w : Nat) :=
  let n := Kron.expand w
  Kron.traces (biasedGram n 0 9) (biasedGram n 9 3) (biasedGram n 12 4)
    (biasedGram n 16 3) (biasedGram n 19 2)

def lo (p : Queue.Code) (i j : Vertex) := if p.fn i < p.fn j then p.fn i else p.fn j
def hi (p : Queue.Code) (i j : Vertex) := if p.fn i < p.fn j then p.fn j else p.fn i

def selectClass (T : Nat) (p : Queue.Code) (i j : Vertex) :=
  FamilyCheck.code T (lo p i j) (hi p i j)

def entry (B : Nat → Nat) (T : Nat) (p : Queue.Code) (i j : Vertex) :=
  frcN (selectClass T p i j) fun c =>
    if Nat.blt c 15 then slot 64 (B c) (pairNo i j) else FactorReplay.bad

def verify (B : Nat → Nat) (t g : Nat) (p : Queue.Code) :=
  p.valid &&
    frcN (PriceMatrix.table g) fun T =>
    frcN (FactorReplay.sum (entry B T p)) fun S =>
      Nat.blt S FactorReplay.bad && Kron.above S t

def pos (x : Nat) := Nat.shiftRight x 180
def rename (x : Nat) : Queue.Code := ⟨x, Nat.shiftRight x 90⟩

def run (B : Nat → Nat) (t : Nat) (b : Block) (x : Nat) :=
  Nat.blt (pos x) b.n && Nat.beq (tag b (pos x)) 10 &&
    verify B t (key b (pos x)) (rename x)

theorem append {B : Nat → Nat} {t : Nat} {b : Block} {xs ys : List Nat}
    (l : allList (run B t b) xs = true) (r : allList (run B t b) ys = true) :
    allList (run B t b) (xs ++ ys) = true :=
  (allList_iff _ _).mpr fun x hx =>
    (List.mem_append.mp hx).elim ((allList_iff _ _).mp l x) ((allList_iff _ _).mp r x)

end Thomson18.Whole.Factor.Permute
