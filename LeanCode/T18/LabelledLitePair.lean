import Mathlib.Order.Fin.Basic
import T18.LabelledLite
import T18.LabelledData

/-! Short pure arithmetic jobs for the univariate minorants. -/
noncomputable section
namespace Thomson18.Labelled.Lite
open CAP.Wsos Queue
abbrev Label := Queue.Vertex
def line : Params := ⟨2816,22,484,10165,21,10,0,0,0,0,0,0,0,0,0⟩
abbrev F := E line

def coord (e : Side) (t : F) : F :=
  let y := (t + nat 1) * nat (2 * 10^9) - (nat e.1 + nat e.2)
  if Nat.blt e.1 e.2 then divide y (e.2 - e.1) else
    if Nat.blt e.2 e.1 then minus (divide y (e.1 - e.2)) else nat 0
def sigma (f : Label → F) := sum 18 fun i => f (vertex i)
def extraF (Cen : Vertex → Vertex → Int) (pen : Bool) (i j : Label) (t : F) : F :=
  let c := Cen i j
  let τ := divide (dif c.toNat (-c).toNat) (2^40)
  if pen then minus (divide (power (t-τ) 2) 5000) else nat 0
structure Raw where
  d : Shape
  rows : List Nat
  indices : Nat
  shares : List Nat
  zones : Nat

def ee (w : Nat) (i j : Label) : Side := ends w (min i j) (max i j)
namespace Raw
def ampRow (R : Raw) (i j : Label) :=
  nth R.rows (CAP.slot 10 R.indices (i.val*18 + j.val))
def shareRow (R : Raw) (i j k : Label) :=
  CAP.slot (45*R.d.ns) (nth R.shares i.val) (j.val*18 + k.val)
def legPart (R : Raw) (i j : Label) (t : F) : F :=
  sum R.d.nz fun l => dotE R.d.ncz R.d.ez
    (Dot.vec R.d.ncz R.zones (18*l+i.val)) (Dot.vec R.d.ncz R.zones (18*l+j.val)) * legE t l

def rootE (R : Raw) (w : Nat) (i j k : Label) (u v t : F) : F :=
  root R.d (R.ampRow i j) (R.ampRow i k) u v t (coord (ee w i j) u) (coord (ee w i k) v)

def pairE (R : Raw) (Cen : Vertex → Vertex → Int) (w : Nat) (pen : Bool) (i j : Label) (t : F) : F :=
  let x := coord (ee w i j) t
  let s := sigma fun k => if i ≠ k ∧ j ≠ k then sh R.d (R.shareRow i j k) x else nat 0
  let h := R.rootE w
  s + (h i i j (nat 1) t t + h i j i t (nat 1) t + h i j j t t (nat 1) +
       h j j i (nat 1) t t + h j i j t (nat 1) t + h j i i t t (nat 1)) +
      nat 2 * R.legPart i j t - extraF Cen pen i j t

def chordE (q : Side) : F :=
  divide (nat q.1 + nat q.2 + dif q.2 q.1 * X0) (2 * 2^60)

def pLhs (R : Raw) (Cen : Vertex → Vertex → Int) (L : Ledger) (w : Nat) (pen : Bool) (i j : Label) : F :=
  let r := chordE (L.edge (min i j) (max i j))
  nat 1 - r * R.pairE Cen w pen i j (nat 1 - divide (power r 2) 2)

end Raw
structure LineBlock where
  deg : Nat
  rank : Nat
  exp : Nat
  M : Nat

def colE (b : LineBlock) (r : Nat) : F :=
  sum b.deg fun a =>
    scaled (CAP.slot 45 b.M (a + b.deg*r)) b.exp * cheb X0 a

def blockE (b : LineBlock) : F :=
  sum b.rank fun r => power (colE b r) 2
structure Minor where
  lo : LineBlock
  hi : LineBlock
  s : Nat
  cp : Nat
  cn : Nat
  n : Nat
  bits : Nat
  p : Nat
  neg : Nat

namespace Minor

def polyE (m : Minor) : F :=
  divide (dif m.cp m.cn +
    sum m.n fun a => dif (CAP.slot m.bits m.p a) (CAP.slot m.bits m.neg a) * cheb X0 (a+1)) m.s
def sqE (m : Minor) : F :=
  (nat 1 + X0)*blockE m.lo + (nat 1-X0)*blockE m.hi
def digits (m : Minor) (n : Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i acc => Nat.add acc
    (Nat.add (CAP.slot m.bits m.p i) (CAP.slot m.bits m.neg i))) n
def test (m : Minor) (r ℓ : Nat) (f : F) : Bool :=
  Nat.blt 0 m.s &&
  (Nat.ble ((m.cn + m.digits m.n)*2^60*10^30) (m.cp*2^60*10^30 + ℓ*r*m.s) &&
   zeroTest (f - (m.polyE + m.sqE)))
end Minor
def cost (n : Nat) (a : F) : Bool :=
  Nat.ble (10^30*a.pos) (10^30*a.neg + n * a.den) &&
    zeroTest (a - divide (dif a.pos a.neg) a.den)
structure Claims where
  raw : Raw
  Cen : Vertex → Vertex → Int
  L : Ledger
  w : Nat
  pen : Bool
  list : List Minor

namespace Claims

def rootE (s : Claims) (i : Label) : F := s.raw.rootE s.w i i i (nat 1) (nat 1) (nat 1)
def labelE (s : Claims) (i : Label) : F := s.raw.legPart i i (nat 1)
def costOK (s : Claims) := allV fun i =>
  cost (Labelled.slot s.L.roots i.val) (s.rootE i) &&
  cost (Labelled.slot s.L.traces i.val) (s.labelE i)

def minor (s : Claims) (i j : Label) :=
  s.list.getD (pairNo (min i j) (max i j)) ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩,0,0,0,0,0,0,0⟩

def balanced (s : Claims) := allPairs fun i j =>
  (s.L.loss i.val j.val == s.L.loss j.val i.val) &&
  allV fun k => s.raw.shareRow i j k == s.raw.shareRow j i k

def upperRow (s : Claims) (i : Label) :=
  allV fun j => if Nat.blt i.val j.val then
    (s.minor i j).test (s.L.edge (min i j) (max i j)).1 (s.L.loss i.val j.val)
      (s.raw.pLhs s.Cen s.L s.w s.pen i j)
  else true

def Upper (s : Claims) : Prop := ∀ i, s.upperRow i = true

end Claims
end Thomson18.Labelled.Lite
