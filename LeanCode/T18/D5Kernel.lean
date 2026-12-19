import T18.FamilyArithmeticKron
import T18.FamilyKernel
import T18.FactorCheck
import CAP.Enum.ListSound

/-! Check a single degree-five witness using one matrix lookup per pair.
The sixth weight is zero. Each minimum hint is checked against all 192 rows.
The stored graph is read from the corresponding census position. -/
noncomputable section
namespace Thomson18.Whole.Factor.Direct
open CAP CAP.Enum Queue FamilyArithmetic

def atEdge (T H a b c d e : Nat) (i j : Vertex) : Nat :=
  frcN (FamilyCheck.code T i j) fun k =>
    if Nat.blt k 15 then
      frcN (Nat.add i.val (Nat.mul 19 j.val)) fun p =>
      FactorReplay.value 192 (col k)
        (slot 40 a p) (slot 40 b p) (slot 40 c p) (slot 40 d p) (slot 40 e p)
        17179869184 (slot 8 H (pairNo i j))
    else FactorReplay.bad

def quoteSum (T H a b c d e : Nat) :=
  frcN (FactorReplay.sum (atEdge T H a b c d e)) fun z =>
    FactorReplay.totalOK z (Nat.add (Kron.traces a b c d e) 309237645312)

def matrix (T H n : Nat) :=
  frcN (FactorReplay.biasedGram n 0 9) fun a =>
  frcN (FactorReplay.biasedGram n 9 3) fun b =>
  frcN (FactorReplay.biasedGram n 12 4) fun c =>
  frcN (FactorReplay.biasedGram n 16 3) fun d =>
  frcN (FactorReplay.biasedGram n 19 2) fun e =>
    quoteSum T H a b c d e

def check (g w H : Nat) :=
  Nat.blt w (1 <<< 6048) &&
  frcN (Kron.expand w) fun n => Kron.encoded w n &&
  frcN (PriceMatrix.table g) fun T => matrix T H n

def pos (x : Nat) := Nat.shiftRight x 7272
def run (b : Block) (x : Nat) :=
  check (key b (pos x)) (Nat.land x (mask 6048)) (Nat.land (Nat.shiftRight x 6048) (mask 1224))

def Valid (b : Block) (xs : List Nat) := allList (run b) xs = true

theorem combine {b : Block} {xs ys : List Nat}
    (l : Valid b xs) (r : Valid b ys) : Valid b (xs ++ ys) :=
  (allList_iff _ _).mpr fun x hx =>
    (List.mem_append.mp hx).elim ((allList_iff _ _).mp l x) ((allList_iff _ _).mp r x)

end Thomson18.Whole.Factor.Direct
