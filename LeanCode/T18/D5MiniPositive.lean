import T18.D5Mini
import T18.FamilyArithmeticTrace

/-! A fast path for the frequent case of nonnegative off-diagonal Gram
entries and small trace. Each of the five packed words is tested once.
All other inputs go through the full signed 153-pair comparison. -/
noncomputable section
namespace Thomson18.Whole.Factor.Direct.Mini.Positive
open CAP CAP.Enum Queue FamilyArithmetic
open FactorReplay (biasedGram bad)
set_option Elab.async false
set_option maxRecDepth 8000

def guard (a b c d e : Nat) : Bool :=
  Trace.small (Kron.traces a b c d e) &&
    (FactorFast.posOK a && (FactorFast.posOK b && (FactorFast.posOK c &&
     (FactorFast.posOK d && FactorFast.posOK e))))

/-- The very same row test, specialized to zero negative rounding debit. -/
def price (T H a b c d e p : Nat) : Nat :=
  frcN (getCode T (ti p)) fun k =>
   if Nat.blt k 15 then
     frcN (gi p) fun r =>
     FactorReplay.bound 192
       (FactorReplay.combine 192 (col k) (read a r) (read b r) (read c r)
         (read d r) (read e r) 17179869184)
       (hint H p) 0
   else bad

def bill (f : Method) (T H a b c d e : Nat) :=
  frcN (FactorFast.addUp 153 (f T H a b c d e)) fun z =>
    FactorReplay.totalOK z (Nat.add (Kron.traces a b c d e) 309237645312)

def body (T H a b c d e : Nat) : Bool :=
  if guard a b c d e then bill price T H a b c d e
  else bill plain T H a b c d e

def test (T H n : Nat) :=
  frcN (biasedGram n 0 9) fun a =>
  frcN (biasedGram n 9 3) fun b =>
  frcN (biasedGram n 12 4) fun c =>
  frcN (biasedGram n 16 3) fun d =>
  frcN (biasedGram n 19 2) fun e =>
    body T H a b c d e

def run := execute test
def Valid (b : Block) (xs : List Nat) := allList (run b) xs = true

theorem combine {b : Block} {xs ys : List Nat}
    (l : Valid b xs) (r : Valid b ys) : Valid b (xs ++ ys) :=
  (allList_iff _ _).mpr fun x hx =>
    (List.mem_append.mp hx).elim ((allList_iff _ _).mp l x) ((allList_iff _ _).mp r x)

end Thomson18.Whole.Factor.Direct.Mini.Positive
