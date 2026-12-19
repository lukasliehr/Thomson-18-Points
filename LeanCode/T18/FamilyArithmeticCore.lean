import T18.FactorBase
import T18.FamilyArithmeticColumns

/-! A hint-free bounded test. This file and its inputs import only Lean4CAP
kernels, the queue's finite labels and the packed constants. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic.Core
open CAP CAP.Enum Queue
open FactorReplay (combine loss S6)

def start : Nat → Nat
  | 0 => 0
  | 1 => 9
  | 2 => 12
  | 3 => 16
  | 4 => 19
  | 5 => 21
  | _ => 25

def signed (w t : Nat) : Int :=
  let v := slot 16 w t
  if v < 32768 then v else (v:Int) - 65536

def idx {n : Nat} [NeZero n] (i : Nat) : Fin n := ⟨i%n, Nat.mod_lt _ (Nat.pos_of_neZero n)⟩

def fold (f : Nat → Int) (n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) 0 (fun i s => s + f i) n

def sum {n : Nat} [NeZero n] (f : Fin n → Int) :=
  fold (fun i => f (idx i)) n

def elt (w : Nat) (i j : Vertex) (k : Fin 5) (r : Nat) :=
  let q := (start k.val + r)*18
  signed w (q+i.val) * signed w (q+j.val)

def z (w : Nat) (i j : Vertex) (k : Fin 5) :=
  fold (elt w i j k) (start (k.val+1)-start k.val)

def wide (v : Fin 5 → Int) :=
  allBelow (fun k => decide (0 ≤ v (idx k)+17179869184)) 5

def pad (v : Fin 5 → Int) (k : Fin 6) : Nat :=
  if h : k.val < 5 then (v ⟨k.val,h⟩ + 17179869184).toNat else 17179869184

def debit (v : Fin 6 → Nat) := loss (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

def word (c : Nat) (v : Fin 6 → Nat) :=
  combine 192 (col c) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

def ok (c p : Nat) (v : Fin 6 → Nat) : Bool :=
  frcN (debit v) fun d =>
  frcN (Nat.add p d) fun x =>
    let s := ones 64 192
    let flags := Nat.mul 9223372036854775808 s
    let adjusted := Nat.add (word c v) (Nat.mul (Nat.sub 9223372036854775808 x) s)
    Nat.blt (Nat.add (S6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (Nat.mul 2 d))
      119185342464 &&
      (Nat.blt x 9223372036854775808 && Nat.beq (Nat.land adjusted flags) flags)

def request (m : Nat → Nat) (w u : Nat) (i j : Vertex) : Bool :=
  if i < j then
    let y := z w i j
    wide y && allBelow (fun c =>
      if (m (pairNo i j)).testBit c then ok c (slot 64 u (pairNo i j)) (pad y) else true) 15
  else true

def pay (u : Nat) (i j : Vertex) : Int := (slot 64 u (pairNo i j):Int) - 2^62

def total (w u : Nat) : Int :=
  (sum fun i : Vertex => sum fun j : Vertex => if i < j then pay u i j else 0) -
    2^26 * sum (fun k : Fin 5 => sum fun i : Vertex => z w i i k)

def passed (m : Nat → Nat) (w u : Nat) :=
  Nat.blt w (1 <<< 6048) &&
    (decide (120084467448*2^42 < total w u / 2^14 * 10^9) && allPairs (request m w u))

end Thomson18.Whole.Factor.FamilyArithmetic.Core

