import CAP.Core.Force
import CAP.Core.Packed

/-!
Degree-six leaf arithmetic for 18 points in natural numbers (C09, C10, C11).
Port of T17/PackedFast.lean, T17/PackedGuard.lean and T17/PackedCompact.lean.

* A factor row uses 18 lanes of 40 bits. The dense row times its strided copy
  (stride 760 bits) gives all 324 products in one multiplication.
* The 25 factor rows have ranks 9,3,4,3,2,4 (offsets 0,9,12,16,19,21).
* A chord table has 448 lanes of 64 bits: 32 segments times 14 Bernstein rows.
* Invalid rows contribute at least 2^112, so the final comparison rejects them.

Only kernel primitives on natural numbers occur in this file.
-/
namespace Thomson18.Leaf
open CAP

noncomputable section

def addUp (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j v => Nat.add v (f j)) n

def sparse (x : Nat) :=
  Nat.land (Nat.mul x (ones 720 18)) (Nat.mul (mask 40) (ones 760 18))

def dense (n j : Nat) :=
  Nat.land (slot 720 n j) (Nat.mul 65535 (ones 40 18))

def gridOnes := Nat.mul (ones 40 18) (ones 760 18)

def product (x y : Nat) :=
  Nat.sub (Nat.add (Nat.mul x y) (Nat.mul 2147483648 gridOnes))
    (Nat.mul 32768 (Nat.add (Nat.mul x (ones 760 18)) (Nat.mul (ones 40 18) y)))

/-- Slot `i + 19*j` (40 bits) holds `2^34 + ∑ rows x i * x j` for signed 16-bit entries. -/
def biasedGram (n start r : Nat) :=
  Nat.add (Nat.mul (Nat.sub 17179869184 (Nat.mul 1073741824 r)) gridOnes)
    (addUp r fun j => frcN (dense n (Nat.add start j)) fun x => product x (sparse x))

/-- Nine-bit slots: pair number `p` of `i < j` holds the Gram slot `i + 19*j`. -/
def address : Nat := 0x153a94fea33e95d427b2a8bd3e79298b40e9d3b9445604efa6cea4f1480bb9b74c9cc9a270076b698f4b9c49624ff763658cb3a54de49117f3adb0c55927e933691c41faea6bb11629e45d226b2287bf1d2d661ac13a8a3bd1e6921873edd0d5612bd38893b18e8d3390435f4e76a3055c9b441d4c44fa2cca3f0c7cb99a6c056a690e7430938774498c7a16f872b497eac4ca18e660268e84f439847614f7723457cab4c214e45f260e44c13

def diag (G : Nat) := addUp 18 fun i => slot 40 G (Nat.mul 20 i)

def s6 (a b c d e f : Nat) := Nat.add (Nat.add (Nat.add a b) (Nat.add c d)) (Nat.add e f)

def negatives (a b c d e f : Nat) :=
  s6 (Nat.sub 17179869184 a) (Nat.sub 17179869184 b) (Nat.sub 17179869184 c)
    (Nat.sub 17179869184 d) (Nat.sub 17179869184 e) (Nat.sub 17179869184 f)

/-- The seven words `W 0 .. W 6` of a table are reduced modulo `2^28736`
(448 lanes and one guard lane), so no signs are needed. -/
def lin (W : Nat → Nat) (a b c d e f : Nat) :=
  Nat.land
    (Nat.add (Nat.add (W 0) (Nat.add (Nat.mul a (W 1)) (Nat.mul b (W 2))))
      (Nat.add (Nat.add (Nat.mul c (W 3)) (Nat.mul d (W 4)))
        (Nat.add (Nat.mul e (W 5)) (Nat.mul f (W 6)))))
    (mask 28736)

def bad := 5192296858534827628530496329220096

def penalize (error value : Nat) := Nat.add (Nat.shiftLeft error 112) value

/-- Minimum of the lanes `14*lo .. 14*hi` of `A`, claimed at `hint`. -/
def tally (A lo hi hint neg : Nat) :=
  frcN (Nat.mul lo 14) fun start =>
  frcN (Nat.mul (Nat.sub hi lo) 14) fun count =>
  frcN (slot 64 A (Nat.add hint start)) fun x =>
  frcN (ones 64 count) fun S =>
    let sliced := Nat.land (Nat.shiftRight A (Nat.mul 64 start)) (mask (Nat.mul 64 count))
    let flags := Nat.mul 9223372036854775808 S
    let shifted := Nat.add sliced (Nat.mul (Nat.sub 9223372036854775808 x) S)
    let misses := Nat.sub flags (Nat.land shifted flags)
    let failure := Nat.add (Nat.add (Nat.shiftRight x 63) misses)
      (Nat.add (Nat.sub hi 32) (Nat.sub (Nat.add hint 1) count))
    penalize failure (Nat.sub (Nat.add x 17179869184) neg)

def amount (W : Nat → Nat) (a b c d e f lo hi hint : Nat) :=
  frcN (negatives a b c d e f) fun neg =>
    penalize (Nat.sub (Nat.add (s6 a b c d e f) (Nat.mul 2 neg)) 119185342463)
      (frcN (lin W a b c d e f) fun A => tally A lo hi hint neg)

/-- `types`: 8-bit table index per pair. `pb`: 6-bit box endpoints (lower, upper) per pair.
`hints`: 9-bit position of the minimal lane inside the selected range. -/
def pair (cat : Nat → Nat → Nat) (types pb hints g₁ g₂ g₃ g₄ g₅ g₆ i : Nat) :=
  frcN (slot 9 address i) fun addr =>
    frcN (slot 8 types i) fun t =>
      amount (cat t) (slot 40 g₁ addr) (slot 40 g₂ addr) (slot 40 g₃ addr)
        (slot 40 g₄ addr) (slot 40 g₅ addr) (slot 40 g₆ addr)
        (slot 6 pb (Nat.mul 2 i)) (slot 6 pb (Nat.add (Nat.mul 2 i) 1)) (slot 9 hints i)

/-- `120084467448 * 2^42 < (total / 2^14) * 10^9`, where the sum of the 153 parts is
biased by `153 * (2^62 + 2^34)` and the trace by `108 * 2^34`. -/
def totalOK (sum trace : Nat) :=
  Nat.blt sum bad &&
    Nat.blt 528137073097458258542592
      (Nat.mul (Nat.div (Nat.sub (Nat.add sum 124515522497539473408)
        (Nat.add 705587963447910334464 (Nat.mul 67108864 trace))) 16384) 1000000000)

abbrev PairSum := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

def checkWith (n : Nat) (p : PairSum) :=
  frcN (biasedGram n 0 9) fun g₁ =>
  frcN (biasedGram n 9 3) fun g₂ =>
  frcN (biasedGram n 12 4) fun g₃ =>
  frcN (biasedGram n 16 3) fun g₄ =>
  frcN (biasedGram n 19 2) fun g₅ =>
  frcN (biasedGram n 21 4) fun g₆ =>
    let tr := s6 (diag g₁) (diag g₂) (diag g₃) (diag g₄) (diag g₅) (diag g₆)
    frcN (addUp 153 (p g₁ g₂ g₃ g₄ g₅ g₆)) fun sum => totalOK sum tr

/-- `n`: 25 rows of 18 lanes of 40 bits, each lane a 16-bit entry plus 32768. -/
def fast (cat : Nat → Nat → Nat) (types pb hints n : Nat) :=
  checkWith n (pair cat types pb hints)

/-- Separate each group of `k` consecutive 16-bit entries by `24*k` zero bits. -/
def spread (k x : Nat) :=
  frcN x fun r =>
    Nat.land (Nat.lor r (Nat.shiftLeft r (Nat.mul 24 k)))
      (Nat.mul (mask (Nat.mul 16 k)) (ones (Nat.mul 40 k) (Nat.div (Nat.add 449 k) k)))

def expand (x : Nat) :=
  spread 1 (spread 2 (spread 4 (spread 8 (spread 16 (spread 32
    (spread 64 (spread 128 (spread 256 x))))))))

/-- Compact leaf record `w`: 450 sixteen-bit factor entries (7200 bits, row-major,
each plus 32768), then 153 nine-bit hints. -/
def check (cat : Nat → Nat → Nat) (types pb w : Nat) : Bool :=
  frcN (expand (Nat.land w (mask 7200))) fun n =>
    frcN (Nat.shiftRight w 7200) fun h => fast cat types pb h n

end
end Thomson18.Leaf
