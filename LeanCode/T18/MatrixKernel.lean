import T18.MatrixProposal
import T18.MatrixData

/-!
# Kernel arithmetic for the local matrix

A ball is a midpoint with bias 2^62, radius and accumulated validity flag.
The unit is 2^-48. The two nested loops check that each proposed coefficient
encloses its computed interval, then bound all 2916 matrix entries.
-/

namespace Thomson18.LocalMatrix
open CAP CAP.Interval
noncomputable section
abbrev Ball := Nat × Nat × Bool
def bias : Nat := 4611686018427387904
def K (n : Nat) : Ball := (Nat.add bias (Nat.shiftLeft n 48), 0, true)
def plus := fadd bias
def minus := fsub bias
def times := fmul 48 bias
def recip := finv 48 bias
def over (x y : Ball) := times x (recip y)
def square (x : Ball) := times x x
def cube (x : Ball) := times (square x) x
def magnitude (x : Ball) : Ball :=
  (Nat.add bias (Nat.add (Nat.sub x.1 bias) (Nat.sub bias x.1)), x.2)
def contain (x y : Ball) : Bool :=
  x.2.2 && Nat.ble (Nat.add x.1 x.2.1) (Nat.add y.1 y.2.1) &&
  Nat.ble (Nat.add y.1 x.2.1) (Nat.add x.1 y.2.1)

def xyz (i k : Nat) : Ball :=
  (slot 64 coordinates (Nat.add (Nat.mul 3 i) k), 1, true)
def prod (i j : Nat) : Ball :=
  plus (plus (times (xyz i 0) (xyz j 0)) (times (xyz i 1) (xyz j 1)))
    (times (xyz i 2) (xyz j 2))
def look (xs i j : Nat) := slot 64 xs (Nat.add (Nat.mul 18 i) j)
def U (i j : Nat) := fsqrt 48 bias (minus (K 2) (times (K 2) (prod i j))) (look witU i j)
def pole (i j : Nat) := Nat.blt i 2 && Nat.blt j 2
def A (i j : Nat) :=
  if pole i j then K 0
  else fsqrt 48 bias (times (K 2) (minus (K 1) (square (prod i j)))) (look witA i j)
def smallH (i j : Nat) :=
  let r := over (K 1) (K 80)
  plus (times r (A i j)) (over (times (plus (K 1) (magnitude (prod i j))) (square r)) (K 2))
def upperV (i j : Nat) :=
  fsqrt 48 bias (plus (square (U i j)) (times (K 2) (smallH i j))) (look witV i j)
def coeffC (i j : Nat) :=
  let u := U i j
  let v := upperV i j
  over (times (K 2) (plus (times (K 2) u) v))
    (times (times (cube u) v) (square (plus u v)))
def coeffB (i j : Nat) :=
  over (times (K 240) (coeffC i j)) (plus (K 240) (coeffC i j))
def coeffT (i j : Nat) := recip (times (K 2) (cube (U i j)))
def B (i j : Nat) : Ball := (look midB i j, 131072, true)
def T (i j : Nat) : Ball := (look midT i j, 131072, true)
def pairOk (i j : Nat) : Bool :=
  Nat.beq i j || (contain (coeffB i j) (B i j) && contain (coeffT i j) (T i j))

def bs (f : Nat → Ball) : Nat → Ball :=
  Nat.rec (motive := fun _ => Ball) (K 0) (fun i s => plus s (f i))
def kr (k l : Nat) (x : Ball) := if Nat.beq k l then x else K 0
def rot (i k j l : Nat) :=
  minus (kr k l (prod i j)) (times (xyz i l) (xyz j k))
def diagTerm (i k l j : Nat) :=
  if Nat.beq i j then K 0
  else minus (times (times (B i j) (xyz j k)) (xyz j l))
    (kr k l (times (prod i j) (T i j)))
def shift := over (K 2092) (K 100000)
def block (i k j l : Nat) :=
  if Nat.beq i j then
    minus (plus (times (times (K 480) (xyz i k)) (xyz i l)) (bs (diagTerm i k l) 18))
      (kr k l shift)
  else plus (times (times (B i j) (xyz j k)) (xyz i l)) (kr k l (T i j))
def value (r c : Nat) := 
  let i := Nat.div r 3
  let k := Nat.mod r 3
  let j := Nat.div c 3
  let l := Nat.mod c 3
  plus (rot i k j l) (block i k j l)

def offset : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i n => Nat.add n (Nat.sub 54 i))
def packedEntry (r c : Nat) :=
  slot 72 rows (Nat.add (offset r) (Nat.sub c r))
def raw (r c : Nat) :=
  if Nat.blt c r then packedEntry c r else packedEntry r c
def factorScale (r c : Nat) := if Nat.beq r c then 33554432 else 16777216
def target (r c : Nat) : Ball :=
  let f := factorScale r c
  (Nat.add (Nat.sub bias (Nat.mul 34359738368 f)) (Nat.mul (raw r c) f), 33554432, true)
def entryOk (r c : Nat) := contain (value r c) (target r c)
def every (f : Nat → Bool) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => b && f i)
def grid (f : Nat → Nat → Bool) (n : Nat) : Bool := every (fun i => every (f i) n) n

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
theorem pair_check : grid pairOk 18 = true := by decide +kernel

theorem entry_check : grid entryOk 54 = true := by decide +kernel

end
end Thomson18.LocalMatrix

