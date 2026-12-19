import T18.OrderedNumerical
import T18.OrderedGrid
import T18.OrderedSigned

/-! Direct signed degree-six root tests for ordered rows.
Each of the eight coarse segments has fourteen Bernstein coefficients.
The pilot uses the original factors and proves an exclusion on the
entire root without even needing the extra order relation. -/
namespace Thomson18.Ordered.Samples
open D6 Slots Zonal CAP
noncomputable section

structure Region where
  lo : Nat
  hi : Nat
  q : Nat
  p : Degree → Nat

def line (r : Region) (k : Nat) : ℤ :=
  ((8:ℤ) - k) * (4*r.lo) + k * (4*r.hi)

def atRow (k : Fin 8) (j : J) : Slots.Row := ⟨14*k.val+j.val, by omega⟩
def pCol (r : Region) (s : Fin 8) (j : J) (i : Degree) := val (r.p i) (atRow s j)
def qCol (r : Region) (s : Fin 8) (j : J) := val r.q (atRow s j)

def test (r : Region) (s : Fin 8) (j : J) : Bool :=
  let a := line r s.val
  let b := line r (s.val+1)
  let d := den a b j
  decide (0 < d) &&
  (decide (qCol r s j * d ≤ 2^26 * num a b 0 j) &&
    Slots.every (fun i : Degree =>
      let u := 2^26 * num a b (i.val+1) j
      decide (pCol r s j i * d ≤ u) && decide (u ≤ (pCol r s j i+1) * d)))

def good (r : Region) : Bool :=
  Slots.fits r.q &&
  (Slots.every (fun i => Slots.fits (r.p i) && Slots.fits (complement (r.p i))) &&
   Slots.every (fun s => Slots.every (test r s)))

structure Sample where
  a : Stage
  c : Cut
  choices : Nat
  factors : Nat
  prices : Nat

abbrev Regions := Fin 8 → Region
namespace Sample

def region (x : Sample) (R : Regions) (p : Pair) : Region :=
  R (idx (slot 4 x.choices p.val))

def F (x : Sample) : Slots.Factors :=
  fun k r i => (slot 16 x.factors (k.val*162+r.val*18+i.val):ℤ)-32768

def m (x : Sample) (i j : Label) : ℤ := slot 64 x.prices (pos i j).val

def scoreTest (x : Sample) (R : Regions) (i j : Label) : Bool :=
  if i < j then
    let r := x.region R (pos i j)
    signedCheck (Slots.gram x.F i j) (x.m i j) r.p r.q
  else true

def raw (x : Sample) : ℤ :=
  Slots.add (fun i : Label => Slots.add fun j : Label => if i < j then x.m i j else 0)
    - 2^26 * Slots.add (fun k : Degree => Slots.add fun i : Label => Slots.gram x.F i i k)

def priceCheck (x : Sample) (R : Regions) :=
  (Slots.every fun i => Slots.every (x.scoreTest R i)) &&
  decide (120084467448 * 2^42 < x.raw / 2^14 * 10^9)

def boxCheck (x : Sample) (R : Regions) :=
  Ordered.every fun p =>
    let r := x.region R p
    let u := atCut x.a x.c p
    Nat.beq r.lo (floorD u.2) && Nat.beq r.hi ((floorD u.1)+1)

end Sample
end
end Thomson18.Ordered.Samples

