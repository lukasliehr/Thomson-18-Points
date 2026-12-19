import T18.QueueKernel

/-! Integer comparisons for the actual chord boxes and the final summation
of signed residual bounds. The third and fourth fields after the chord
table give directed losses and the two costs per label. The triple
entries carry a 2^127 bias. One unit of every energy term is 10^-30. -/
namespace Thomson18.Labelled
open Queue
noncomputable section

structure Ledger where
  chords : Nat
  triples : List Nat
  losses : Nat
  roots : Nat
  traces : Nat

def slot (n i : Nat) : Nat := Nat.land (2^128-1) (Nat.shiftRight n (128*i))

def Ledger.edge (t : Ledger) (i j : Vertex) : Nat × Nat :=
  let v := Nat.shiftRight t.chords (128 * pairNo i j)
  (Nat.land (2^64-1) v, Nat.land (2^64-1) (Nat.shiftRight v 64))

/-- For each upper triangular entry the endpoints of the product
interval have the scale of Queue.ends, the chord has denominator 2^60. -/
def Ledger.chordCheck (t : Ledger) (w : Nat) : Bool :=
  allPairs fun i j =>
    if Nat.blt i.val j.val then
      let ab := ends w i j
      let ss := t.edge i j
      Nat.blt ab.1 ab.2 &&
      (Nat.blt 0 ss.1 &&
      (Nat.blt ss.1 ss.2 &&
      (Nat.ble (ss.1^2 * 10^9 + 2*ab.2 * 2^120) (4*10^9 * 2^120) &&
       Nat.ble (4*10^9 * 2^120) (ss.2^2 * 10^9 + 2*ab.1 * 2^120))))
    else true

def Ledger.net (t : Ledger) (i j k : Nat) : Nat :=
  slot (t.triples.getD i 0) (j * 18 + k)

def Ledger.loss (t : Ledger) (i j : Nat) : Nat := slot t.losses (i*18+j)

def sum18 (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k r => Nat.add r (f k)) 18

def Ledger.credit (t : Ledger) : Nat :=
  sum18 fun i => sum18 fun j => sum18 fun k =>
    if i != j && i != k && j != k then t.net i j k else 2^127

def Ledger.debit (t : Ledger) : Nat :=
  sum18 fun i => sum18 fun j => if i != j then t.loss i j else 0

def Ledger.fixed (t : Ledger) : Nat :=
  sum18 fun i => slot t.roots i + slot t.traces i

def Ledger.totalCheck (t : Ledger) (b : Nat) : Bool :=
  Nat.ble (18^3 * 2^127 + 3*t.debit + 6*t.fixed + 6*b*10^12) t.credit

def Ledger.valid (t : Ledger) (w b : Nat) : Bool := t.chordCheck w && t.totalCheck b

end
end Thomson18.Labelled
