import T18.MarkedData
import CAP.Interval.Kernel

/-! # A direct interval checker for the two cleared C03 forms

All arithmetic uses CAP.Interval's integer balls at binary scale 2^100.
The weights, knot data and triangular slots are read directly from the
same objects as the analytic forms. -/
namespace Thomson18.Marked.Cell
open CAP CAP.Interval
noncomputable section

abbrev I := Nat × Nat × Bool
def bias := 6277101735386680763835789423207666416102355444464034512913
def k (n : Nat) : I := (Nat.add bias (Nat.shiftLeft n 100),0,true)
def a := fadd bias
def s := fsub bias
def m := fmul 100 bias
def d (u v : I) := m u (finv 100 bias v)
def sq (u : I) := m u u
def cb (u : I) := m (sq u) u
def int (u : Int) := s (k u.toNat) (k (-u).toNat)
def split52 (u : Int) := d (int u) (k 4503599627370496)
def scale52 (u : Nat) := d (k u) (k 4503599627370496)
def radius (n e : Nat) : I :=
  (Nat.add bias (Nat.shiftLeft n 80), Nat.shiftLeft 1 e, true)
def ok (b : I) := b.2.2 && Nat.ble (Nat.add bias b.2.1) b.1

def pw (u : I) : Nat → I :=
  Nat.rec (motive := fun _ => I) (k 1) (fun _ x => m x u)
def sum (n : Nat) (f : Nat → I) : I :=
  Nat.rec (motive := fun _ => I) (k 0) (fun i x => a x (f i)) n
def off (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i x => Nat.add x (Nat.sub n i))
def digit (D : Endpoint) (b i j : Nat) : Nat :=
  slot 160 (raw D b).1 (Nat.add (off (params b).n i) (Nat.sub j i))
def lower (D : Endpoint) (b i j : Nat) : I :=
  (Nat.add (Nat.sub bias (Nat.shiftLeft 1125899906842624 47))
    (Nat.shiftLeft (digit D b i j) 47), 0, true)
def entry (D : Endpoint) (b i j : Nat) : I :=
  if Nat.beq i j then a (lower D b i i) (lower D b i i)
  else if Nat.blt i j then lower D b i j else lower D b j i

def ch (u : I) : Nat → I
  | 0 => k 1
  | 1 => u
  | n+2 => s (m (m (k 2) u) (ch u (n+1))) (ch u n)
def leg (u : I) : Nat → I
  | 0 => k 1
  | 1 => u
  | n+2 => d (s (m (m (a (m (k 2) (k n)) (k 3)) u) (leg u (n+1)))
      (m (a (k n) (k 1)) (leg u n))) (a (k n) (k 2))
def q (u v w : I) : Nat → I
  | 0 => k 1
  | 1 => s w (m u v)
  | n+2 => s (m (m (k 2) (s w (m u v))) (q u v w (n+1)))
      (m (m (s (k 1) (sq u)) (s (k 1) (sq v))) (q u v w n))

def arg (u : I) := d (a (m (k 250) u) (k 32)) (k 218)
def basisB (b : Nat) (u : I) (z : Nat) :=
  if Nat.blt z (Nat.sub 13 b) then ch (arg u) z else k 0
def bmul (u : I) (v : I) :=
  if Nat.beq u.1 bias && Nat.beq u.2.1 0 && u.2.2 then k 0
  else m u v
def form (D : Endpoint) (b : Nat) (f g : Nat → I) :=
  sum (params b).n fun i =>
    bmul (f i) (sum (params b).n fun j => m (entry D b i j) (g j))
def kernel (D : Endpoint) (u v w : I) (b : Nat) :=
  m (form D b (basisB b u) (basisB b v)) (q u v w b)
def force (D : Endpoint) (u : I) :=
  sum 12 (fun j => m (split52 (D.force.getD j 0)) (ch (arg u) j))
def legs (D : Endpoint) (u : I) :=
  sum 12 (fun j => m (scale52 (D.leg.getD j 0)) (leg u (j+1)))
def dotB (x : I) := s (k 1) (d (sq x) (k 2))
def roots (D : Endpoint) (S u v w f g : I) :=
  a (m S (sum 13 (kernel D u v w)))
    (d (a (m (force D u) (m g (s w (m u v)))) (m (force D v) (m f (s w (m v u))))) (k 2))
def radialB (D : Endpoint) (S x u f : I) :=
  d (s (s (m (sq x) f) (m (m (k 2) S) (legs D u)))
    (m (k 2) (roots D S u u (k 1) f f))) (k 16)
def plain (D : Endpoint) (x y z : I) :=
  let S := cb (m (m x y) z)
  let u := dotB x
  let v := dotB y
  let w := dotB z
  let f := cb (m y z)
  let g := cb (m x z)
  let h := cb (m x y)
  s (s (a (a (radialB D S x u f) (radialB D S y v g)) (radialB D S z w h))
    (m (k 2) (a (a (roots D S u v w f g) (roots D S u w v f h)) (roots D S v w u g h))))
    (m S (a (a (scale52 D.bound) (split52 D.tau)) (d (m (k 18) (legs D (k 1))) (k 816))))

end
end Thomson18.Marked.Cell

