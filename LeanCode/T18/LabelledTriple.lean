import T18.LabelledSquares

/-! The labelled triple check. A key contains the three product intervals,
three shares and six directed feature rows. The triple check depends on
no information about the labels beyond this key. -/
noncomputable section
namespace Thomson18.Labelled.K
open CAP.Wsos

structure Shape where
  ns : ℕ
  es : ℕ
  nk : ℕ
  ea : ℕ
  nc : ℕ
  nz : ℕ
  ez : ℕ
  ncz : ℕ

structure Valid (s : Shape) : Prop where
  pos : 0 < s.nc
  le : s.nc ≤ 1024
  zpos : 0 < s.ncz
  zle : s.ncz ≤ 1024

abbrev Side := ℕ × ℕ

structure Key where
  x : Side
  y : Side
  z : Side
  px : ℕ
  py : ℕ
  pz : ℕ
  ix : ℕ
  iy : ℕ
  jx : ℕ
  jz : ℕ
  ky : ℕ
  kz : ℕ
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

variable {P : Params}

def affine (s : Side) (x : E P) : E P :=
  divide (nat s.1 + nat s.2 + dif s.2 s.1 * x) (2 * 10^9) - nat 1

def sh (d : Shape) (p : ℕ) (x : E P) :=
  sum d.ns fun a => scaled (CAP.slot 45 p a) d.es * cheb x a

def idx (d : Shape) (m a : ℕ) := Nat.add (m * (2*d.nk+1-m) / 2) a

def dotE (n e : ℕ) (f g : ℕ → ℕ) : E P :=
  quot (Dot.pos n f g) (Dot.neg n f g) e

def beta (d : Shape) (f g m : ℕ) (x y : E P) : E P :=
  sum (d.nk-m) fun a => sum (d.nk-m) fun b =>
    dotE d.nc d.ea (Dot.vec d.nc f (idx d m a)) (Dot.vec d.nc g (idx d m b)) *
      cheb x a * cheb y b

def root (d : Shape) (f g : ℕ) (u v w x y : E P) : E P :=
  sum d.nk fun m => beta d f g m x y * circ u v w m

def lhs (P : Params) (d : Shape) (k : Key) : E P :=
  let u := affine k.x X0
  let v := affine k.y X1
  let w := affine k.z X2
  sh d k.px X0 + sh d k.py X1 + sh d k.pz X2 -
    nat 2 * (root d k.ix k.iy u v w X0 X1 + root d k.jx k.jz u w v X0 X2 +
      root d k.ky k.kz v w u X1 X2)

structure Bundle where
  one : Block
  xlo : Block
  xhi : Block
  ylo : Block
  yhi : Block
  zlo : Block
  zhi : Block
  det : Block

structure Rem where
  S : ℕ
  cp : ℕ
  cn : ℕ
  p : ℕ
  n : ℕ

def discr (u v w : E P) : E P := nat 1 + nat 2*u*v*w - u*u - v*v - w*w

def bonus (hP : Fit P) (e : ℕ) (t : Bundle) (u v w : E P) : E P :=
  let sq := squares hP e (P.d-1) (Nat.sub_le _ _)
  squares hP e P.d le_rfl t.one +
  (nat 1 + X0) * sq t.xlo + (nat 1 - X0) * sq t.xhi +
  (nat 1 + X1) * sq t.ylo + (nat 1 - X1) * sq t.yhi +
  (nat 1 + X2) * sq t.zlo + (nat 1 - X2) * sq t.zhi +
  discr u v w * squares hP e (P.d-2) (Nat.sub_le _ _) t.det

def Rem.valid (r : Rem) (a : E P) : Bool :=
  check r.S (a - divide (dif r.cp r.cn) r.S) r.p r.n

def Rem.credit (P : Params) (r : Rem) (fl : ℕ) : Bool :=
  Nat.ble (fl*r.S + 10^30*(r.cn + chebSum P r.p + chebSum P r.n)) (10^30*r.cp + 2^127*r.S)

def test (hP : Fit P) (d : Shape) (k : Key) (fl : ℕ) (t : Bundle) (r : Rem) : Bool :=
  r.credit P fl && r.valid
    (lhs P d k - bonus hP d.ea t (affine k.x X0) (affine k.y X1) (affine k.z X2))

def colBlock (w : Nat) (offsets : List Nat) (n bits cd : Nat) : Block :=
  ⟨n, fun i => spreadDot w (CAP.mask w) offsets (Nat.shiftRight cd (Nat.mul i bits)) 0⟩

end Thomson18.Labelled.K
