import CAP.Core.Force
import CAP.Core.Packed
import CAP.Enum.Kernel
import T18.WholeKernel
import T18.FactorConst
import T18.FactorTab5
import T18.FactorTab6

/-!
Natural-number checker for the whole-graph factor certificates of degree five and six
(blueprint C08, test V05). It follows the accelerated leaf checker of the 17-point
project (T17/PackedFast.lean, PackedGuard.lean, PackedCompact.lean).

* A factor row has 18 lanes of 40 bits. The dense row times its copy with stride 760
  gives all 324 biased products in one multiplication.
* The contact classes of all pairs come from the 156-bit graph word by a fixed number
  of multiplications: the adjacency matrix, the common-neighbour counts and the counts
  of sparse common neighbours, in 19-bit lanes.
* A table column has one lane of 80 bits per Bernstein row above lane 0. Lane 0 adds
  the multipliers. The claimed minimum of a pair is compared with all rows by one
  subtraction and one mask. A failed comparison or a class without table adds a
  multiple of 2^220, and the final test rejects such a sum.

Only kernel primitives on natural numbers occur. `T18/FactorSound.lean` proves that
`check5` and `check6` imply `Whole.Factor.Certificate`.
-/
noncomputable section
namespace Thomson18.FactorFast
open CAP

def addUp (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j v => Nat.add v (f j)) n

/-! ### Gram words -/

/-- Row `r` of the expanded factor word: 18 lanes of 40 bits, entries below 2^16. -/
def dense (U r : Nat) : Nat := Nat.land (Nat.shiftRight U (Nat.mul 720 r)) cD16

def sparse (x : Nat) : Nat := Nat.land (Nat.mul x cO720) cM40S

def product (x y : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.mul x y) cG31)
    (Nat.mul 32768 (Nat.add (Nat.mul x cO760) (Nat.mul cO40 y)))

/-- Slot `i + 19 j` (40 bits) holds `2^34 + Σ rows x i * x j` for signed 16-bit entries. -/
def biasedGram (U start r : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.sub 17179869184 (Nat.mul 1073741824 r)) cGRID)
    (addUp r fun t => frcN (dense U (Nat.add start t)) fun x => product x (sparse x))

/-- Sum of the 18 diagonal slots. -/
def diagSum (G : Nat) : Nat := Nat.mod (Nat.land G cDIAG) cM800

/-- Every slot `i < j` is at least 2^34: the inner product is nonnegative. -/
def posOK (G : Nat) : Bool := Nat.beq (Nat.land G cHIU) cHIU

/-! ### Contact classes -/

/-- Bit `18 u + v` is the adjacency of `u` and `v`. -/
def adjBits (g : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.mul g cO335) cO336) cTREV) 52080) cM336

/-- The same bits in lanes of 19 bits: bit `19 (18 u + v)`. -/
def spread19 (adj : Nat) : Nat :=
  Nat.land (Nat.mul (Nat.land (Nat.mul adj cO324) cM18R) cO18) cO19A

/-- Lane `v` (19 bits) is the number of common neighbours of `u` and `v`. -/
def rowC (adj NB u : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.shiftRight
    (Nat.mul (Nat.land (Nat.shiftRight adj (Nat.mul 18 u)) 262143) cO343) 17) cO342) NB)
      5814) cM342

/-- Lane-wise test `2 ≤ c` for lanes at most 33. -/
def flag2 (C : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.add C cT30) 5) cO19

def step1 (adj NB u : Nat) : Nat :=
  frcN (rowC adj NB u) fun C =>
  frcN (Nat.land (Nat.shiftRight NB (Nat.mul 342 u)) cM342) fun y =>
    Nat.add (Nat.shiftLeft (Nat.add C (Nat.mul 32 y)) (Nat.mul 342 u))
      (Nat.shiftLeft (Nat.sub y (Nat.land y (flag2 C))) (Nat.mul 342 (Nat.add 18 u)))

/-- Lane `v` is the number of common sparse neighbours of `u` and `v`. -/
def rowZ (SB u : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.shiftRight
    (Nat.mul (Nat.land (Nat.shiftRight SB (Nat.mul 342 u)) cM342) cO361) 323) cM19R) SB)
      5814) cM342

def step2 (SB u : Nat) : Nat := Nat.shiftLeft (flag2 (rowZ SB u)) (Nat.mul 342 u)

/-- Lane `18 u + v` (19 bits) is `c + 32 e + 64 z`: common count, edge, and whether at
least two common neighbours are sparse for both. -/
def classes (g : Nat) : Nat :=
  frcN (adjBits g) fun adj =>
  frcN (spread19 adj) fun NB =>
  frcN (addUp 18 (step1 adj NB)) fun acc =>
  frcN (Nat.shiftRight acc 6156) fun SB =>
    Nat.add (Nat.land acc cM6156) (Nat.mul 64 (addUp 18 (step2 SB)))

/-! ### One pair -/

/-- The claimed minimum: the lane of `A` named by the hint, without its flag bit. -/
def minAt (A H hsh : Nat) : Nat :=
  Nat.land (Nat.shiftRight A (Nat.mul 80 (Nat.land (Nat.shiftRight H hsh) 255))) cX79

/-- Minimum, multiplier sum (shift 100), debit (shift 160), failures (shift 220). -/
def finish (FL S A x neg : Nat) : Nat :=
  Nat.add (Nat.add x (Nat.shiftLeft (Nat.land A cM80) 100))
    (Nat.add (Nat.shiftLeft neg 160)
      (Nat.shiftLeft (Nat.sub FL (Nat.land (Nat.sub A (Nat.mul x S)) FL)) 220))

abbrev Neg5 := Nat → Nat → Nat → Nat → Nat → Nat
abbrev Neg6 := Nat → Nat → Nat → Nat → Nat → Nat → Nat

def neg5 : Neg5 := fun a b c d e =>
  Nat.add (Nat.add (Nat.add (Nat.sub 17179869184 a) (Nat.sub 17179869184 b))
    (Nat.add (Nat.sub 17179869184 c) (Nat.sub 17179869184 d))) (Nat.sub 17179869184 e)
def zero5 : Neg5 := fun _ _ _ _ _ => 0

def neg6 : Neg6 := fun a b c d e f =>
  Nat.add (Nat.add (Nat.add (Nat.sub 17179869184 a) (Nat.sub 17179869184 b))
    (Nat.add (Nat.sub 17179869184 c) (Nat.sub 17179869184 d)))
    (Nat.add (Nat.sub 17179869184 e) (Nat.sub 17179869184 f))
def zero6 : Neg6 := fun _ _ _ _ _ _ => 0

def lin5 (t c1 c2 c3 c4 c5 a1 a2 a3 a4 a5 : Nat) : Nat :=
  Nat.add t (Nat.add (Nat.add (Nat.mul a1 c1) (Nat.mul a2 c2))
    (Nat.add (Nat.add (Nat.mul a3 c3) (Nat.mul a4 c4)) (Nat.mul a5 c5)))

def lin6 (t c1 c2 c3 c4 c5 c6 a1 a2 a3 a4 a5 a6 : Nat) : Nat :=
  Nat.add t (Nat.add (Nat.add (Nat.mul a1 c1) (Nat.mul a2 c2))
    (Nat.add (Nat.add (Nat.mul a3 c3) (Nat.mul a4 c4))
      (Nat.add (Nat.mul a5 c5) (Nat.mul a6 c6))))

def value5 (negf : Neg5) (H hsh t c1 c2 c3 c4 c5 a1 a2 a3 a4 a5 : Nat) : Nat :=
  frcN (lin5 t c1 c2 c3 c4 c5 a1 a2 a3 a4 a5) fun A =>
  frcN (minAt A H hsh) fun x => finish cFL5 cS5 A x (negf a1 a2 a3 a4 a5)

def value6 (negf : Neg6) (H hsh t c1 c2 c3 c4 c5 c6 a1 a2 a3 a4 a5 a6 : Nat) : Nat :=
  frcN (lin6 t c1 c2 c3 c4 c5 c6 a1 a2 a3 a4 a5 a6) fun A =>
  frcN (minAt A H hsh) fun x => finish cFL6 cS6 A x (negf a1 a2 a3 a4 a5 a6)

/-- `gsh = 40 (i + 19 j)`, `csh = 19 (18 i + j)`, `hsh = 8 (j (j-1) / 2 + i)`. -/
def term5 (negf : Neg5) (W H g1 g2 g3 g4 g5 gsh csh hsh : Nat) : Nat :=
  pick5 (Nat.land (Nat.shiftRight W csh) cM19) (fun t c1 c2 c3 c4 c5 =>
    value5 negf H hsh t c1 c2 c3 c4 c5
      (Nat.land (Nat.shiftRight g1 gsh) cM40) (Nat.land (Nat.shiftRight g2 gsh) cM40)
      (Nat.land (Nat.shiftRight g3 gsh) cM40) (Nat.land (Nat.shiftRight g4 gsh) cM40)
      (Nat.land (Nat.shiftRight g5 gsh) cM40)) cBAD

def term6 (negf : Neg6) (W H g1 g2 g3 g4 g5 g6 gsh csh hsh : Nat) : Nat :=
  pick6 (Nat.land (Nat.shiftRight W csh) cM19) (fun t c1 c2 c3 c4 c5 c6 =>
    value6 negf H hsh t c1 c2 c3 c4 c5 c6
      (Nat.land (Nat.shiftRight g1 gsh) cM40) (Nat.land (Nat.shiftRight g2 gsh) cM40)
      (Nat.land (Nat.shiftRight g3 gsh) cM40) (Nat.land (Nat.shiftRight g4 gsh) cM40)
      (Nat.land (Nat.shiftRight g5 gsh) cM40) (Nat.land (Nat.shiftRight g6 gsh) cM40)) cBAD

/-! ### All pairs -/

/-- Sum over `i < j` of `f (40 (i + 19 j)) (19 (18 i + j)) (8 (j (j-1)/2 + i))`. -/
def pairLoop (f : Nat → Nat → Nat → Nat) : Nat :=
  addUp 18 fun j =>
    frcN (Nat.div (Nat.mul j (Nat.sub j 1)) 2) fun tj =>
      addUp j fun i =>
        f (Nat.mul 40 (Nat.add i (Nat.mul 19 j))) (Nat.mul 19 (Nat.add (Nat.mul 18 i) j))
          (Nat.mul 8 (Nat.add tj i))

/-- `120084467448 * 2^42 < (total / 2^14) * 10^9`, where the sum of the 153 minima is
biased by `153 * 2^65 + 2^28 * (sum of multipliers)` and the trace by `18 d * 2^34`. -/
def accept (d S tr : Nat) : Bool :=
  Nat.blt S cBAD &&
  Nat.blt (Nat.mul 120084467448 4398046511104)
    (Nat.mul (Nat.shiftRight (Nat.sub
        (Nat.add (Nat.mod S cP100) (Nat.mul (Nat.mul 18 d) 1152921504606846976))
        (Nat.add (Nat.add (Nat.shiftRight S 160) (Nat.mul 153 36893488147419103232))
          (Nat.add (Nat.mul 268435456 (Nat.mod (Nat.shiftRight S 100) cP60))
            (Nat.mul 67108864 tr)))) 14)
      1000000000)

def body5 (negf : Neg5) (W H g1 g2 g3 g4 g5 : Nat) : Bool :=
  frcN (pairLoop (term5 negf W H g1 g2 g3 g4 g5)) fun S =>
    accept 5 S (Nat.add (Nat.add (Nat.add (diagSum g1) (diagSum g2))
      (Nat.add (diagSum g3) (diagSum g4))) (diagSum g5))

def body6 (negf : Neg6) (W H g1 g2 g3 g4 g5 g6 : Nat) : Bool :=
  frcN (pairLoop (term6 negf W H g1 g2 g3 g4 g5 g6)) fun S =>
    accept 6 S (Nat.add (Nat.add (Nat.add (diagSum g1) (diagSum g2))
      (Nat.add (diagSum g3) (diagSum g4))) (Nat.add (diagSum g5) (diagSum g6)))

/-! ### Records -/

/-- Move the upper half of every group of entries up by `s` bits. -/
def spread (m s x : Nat) : Nat :=
  frcN x fun r => Nat.land (Nat.lor r (Nat.shiftLeft r s)) m

/-- 378 entries of 16 bits to lanes of 40 bits. -/
def expand5 (x : Nat) : Nat :=
  spread cSP5_1 24 (spread cSP5_2 48 (spread cSP5_4 96 (spread cSP5_8 192
    (spread cSP5_16 384 (spread cSP5_32 768 (spread cSP5_64 1536
      (spread cSP5_128 3072 (spread cSP5_256 6144 x))))))))

/-- 450 entries of 16 bits to lanes of 40 bits. -/
def expand6 (x : Nat) : Nat :=
  spread cSP6_1 24 (spread cSP6_2 48 (spread cSP6_4 96 (spread cSP6_8 192
    (spread cSP6_16 384 (spread cSP6_32 768 (spread cSP6_64 1536
      (spread cSP6_128 3072 (spread cSP6_256 6144 x))))))))

/-- `g`: graph word. `r`: 378 factor entries of 16 bits (each plus 32768, row-major),
then 153 eight-bit hints and one mode bit: with mode 0 all inner products of
different labels must be nonnegative and no rounding debit is computed. -/
def check5 (g r : Nat) : Bool :=
  frcN (expand5 (Nat.land r cMP5)) fun U =>
  frcN (Nat.shiftRight r 6048) fun H =>
  frcN (biasedGram U 0 9) fun g1 =>
  frcN (biasedGram U 9 3) fun g2 =>
  frcN (biasedGram U 12 4) fun g3 =>
  frcN (biasedGram U 16 3) fun g4 =>
  frcN (biasedGram U 19 2) fun g5 =>
  frcN (classes g) fun W =>
    cond (Nat.beq (Nat.shiftRight H 1224) 0)
      (posOK g1 && (posOK g2 && (posOK g3 && (posOK g4 && (posOK g5 &&
        body5 zero5 W H g1 g2 g3 g4 g5)))))
      (body5 neg5 W H g1 g2 g3 g4 g5)

/-- As `check5`, with 450 entries and six Gram words. -/
def check6 (g r : Nat) : Bool :=
  frcN (expand6 (Nat.land r cMP6)) fun U =>
  frcN (Nat.shiftRight r 7200) fun H =>
  frcN (biasedGram U 0 9) fun g1 =>
  frcN (biasedGram U 9 3) fun g2 =>
  frcN (biasedGram U 12 4) fun g3 =>
  frcN (biasedGram U 16 3) fun g4 =>
  frcN (biasedGram U 19 2) fun g5 =>
  frcN (biasedGram U 21 4) fun g6 =>
  frcN (classes g) fun W =>
    cond (Nat.beq (Nat.shiftRight H 1224) 0)
      (posOK g1 && (posOK g2 && (posOK g3 && (posOK g4 && (posOK g5 && (posOK g6 &&
        body6 zero6 W H g1 g2 g3 g4 g5 g6))))))
      (body6 neg6 W H g1 g2 g3 g4 g5 g6)

/-! ### Ranges of a census block -/

def blockAt (xs : List Whole.Block) (k : Nat) : Whole.Block := xs.getD k ⟨0, 0, 0⟩

/-- All records `lo ≤ i < lo + n` of the block with tag `tg` pass `chk` on the record
found in slot `slot 12 pos (i - lo)` of `data` (slot width `w`). -/
def rangeOK (chk : Nat → Nat → Bool) (tg w : Nat) (b : Whole.Block) (pos data lo n : Nat) :
    Bool :=
  frcN b.graphs fun gs =>
  frcN b.tags fun ts =>
    CAP.Enum.allBelow (fun t =>
      cond (Nat.beq (Nat.land 4095 (Nat.shiftRight ts (Nat.mul 12 (Nat.add lo t)))) tg)
        (frcN (slot w data (slot 12 pos t)) fun r =>
          chk (Nat.land (Nat.shiftRight gs (Nat.mul 156 (Nat.add lo t)))
            (Nat.sub (Nat.shiftLeft 1 156) 1)) r)
        true) n

end Thomson18.FactorFast
