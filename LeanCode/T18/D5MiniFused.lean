import T18.D5MiniPositive

noncomputable section
namespace Thomson18.Whole.Factor.Direct.Mini.Fused
open CAP CAP.Enum Queue FamilyArithmetic
open FactorReplay (bad biasedGram S6)
open FactorFast (posOK diagSum)
set_option Elab.async false
/-! Condense the class-dependent term into a single natural number.
The sixth Gram weight is exactly zero. A single residue per packed word
replaces the 18 diagonal lookups. -/

def initial (k : Nat) :=
  Nat.add (Nat.mul 27381885734412615680 unitWord) (Nat.mul 1073741824 (col k 0))
def const (k : Nat) := Nat.sub (initial k) (corr k)
def fast (k a b c d e : Nat) : Nat :=
  Nat.sub
    (Nat.add (const k) (Nat.add
      (Nat.add (Nat.mul a (col k 1)) (Nat.mul b (col k 2)))
      (Nat.add (Nat.add (Nat.mul c (col k 3)) (Nat.mul d (col k 4))) (Nat.mul e (col k 5)))))
    (Nat.mul (Nat.mul 268435456 (Nat.add (Nat.add (Nat.add a b) (Nat.add c d)) e)) unitWord)

def reduced (w h : Nat) : Nat :=
  frcN (Nat.land (Nat.shiftRight w (Nat.mul 64 h)) 18446744073709551615) fun x =>
    cond (Nat.blt h 192 && Nat.blt x 9223372036854775808 &&
      Nat.beq (Nat.land (Nat.add w (Nat.mul (Nat.sub 9223372036854775808 x) unitWord)) flags) flags)
      (Nat.add x 17179869184) bad

def step (T H a b c d e u v z : Nat) :=
  frcN (getCode T v) fun k =>
    cond (Nat.blt k 15)
      (frcN u fun r =>
        frcN (fast k (read a r) (read b r) (read c r) (read d r) (read e r)) fun w =>
        reduced w (Nat.land (Nat.shiftRight H z) 255)) bad

abbrev Sum := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
def table (T H a b c d e : Nat) : Nat :=
  FactorFast.addUp 153 fun p => step T H a b c d e (gi p) (ti p) (Nat.mul 8 p)

def trace (a b c d e : Nat) : Nat :=
  S6 (diagSum a) (diagSum b) (diagSum c) (diagSum d) (diagSum e) 0

def body (f : Sum) (T H a b c d e : Nat) :=
  frcN (trace a b c d e) fun t =>
    cond (Trace.small t && (posOK a && (posOK b && (posOK c && (posOK d && posOK e)))))
      (frcN (f T H a b c d e) fun z =>
        FactorReplay.totalOK z (Nat.add t 309237645312))
      (Positive.bill plain T H a b c d e)

def cost (f : Sum) (T H n : Nat) :=
  frcN (biasedGram n 0 9) fun a =>
  frcN (biasedGram n 9 3) fun b =>
  frcN (biasedGram n 12 4) fun c =>
  frcN (biasedGram n 16 3) fun d =>
  frcN (biasedGram n 19 2) fun e =>
    body f T H a b c d e

def run := execute (cost table)
def Valid (b : Block) (xs : List Nat) := allList (run b) xs = true

theorem combine {b : Block} {xs ys : List Nat}
    (l : Valid b xs) (r : Valid b ys) : Valid b (xs ++ ys) :=
  (allList_iff _ _).mpr fun x hx =>
    (List.mem_append.mp hx).elim ((allList_iff _ _).mp l x) ((allList_iff _ _).mp r x)

end Thomson18.Whole.Factor.Direct.Mini.Fused
