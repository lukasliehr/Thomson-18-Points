import CAP.Wsos.Kernel
import CAP.Enum.ListSound
import Mathlib.Logic.Equiv.Defs

/-! Integer fields of the expression checker, with all real, matrix and
polynomial imports omitted. The soundness module proves exact compatibility
of these projection operations with the real polynomial definitions. -/
noncomputable section
namespace Thomson18.Labelled.Lite
open CAP.Wsos

structure E (P : Params) where
  pos : Nat
  neg : Nat
  den : Nat
  mass : Nat
  degree : Nat

variable {P : Params}

def nat (n : Nat) : E P where
  pos := n
  neg := 0
  den := 1
  mass := n
  degree := 0

def X0 : E P where
  pos := 1 <<< P.W
  neg := 0
  den := 1
  mass := 1
  degree := 1

def X1 : E P where
  pos := 1 <<< (P.W*P.k1)
  neg := 0
  den := 1
  mass := 1
  degree := 1

def X2 : E P where
  pos := 1 <<< (P.W*P.k2)
  neg := 0
  den := 1
  mass := 1
  degree := 1

def times (a b : E P) : E P where
  pos := Nat.add (Nat.mul a.pos b.pos) (Nat.mul a.neg b.neg)
  neg := Nat.add (Nat.mul a.pos b.neg) (Nat.mul a.neg b.pos)
  den := Nat.mul a.den b.den
  mass := Nat.mul a.mass b.mass
  degree := Nat.add a.degree b.degree

def stretch (a b : Nat) := Nat.div b (Nat.gcd a b)

def plus (a b : E P) : E P where
  pos := Nat.add (Nat.mul (stretch a.den b.den) a.pos) (Nat.mul (stretch b.den a.den) b.pos)
  neg := Nat.add (Nat.mul (stretch a.den b.den) a.neg) (Nat.mul (stretch b.den a.den) b.neg)
  den := Nat.mul a.den (stretch a.den b.den)
  mass := Nat.add (Nat.mul (stretch a.den b.den) a.mass) (Nat.mul (stretch b.den a.den) b.mass)
  degree := max a.degree b.degree

def minus (a : E P) : E P where
  pos := a.neg
  neg := a.pos
  den := a.den
  mass := a.mass
  degree := a.degree

instance : Add (E P) := ⟨plus⟩
instance : Sub (E P) := ⟨fun a b => plus a (minus b)⟩
instance : Mul (E P) := ⟨times⟩

def divide (a : E P) (n : Nat) : E P :=
  { a with den := Nat.mul a.den (max 1 n) }

def zeroTest (a : E P) : Bool :=
  Nat.beq a.pos a.neg && Nat.ble a.degree P.D && Nat.blt a.mass ((1 <<< (P.W - 1)))

def sum (n : Nat) (f : Nat → E P) : E P :=
  Nat.rec (motive := fun _ => E P) (nat 0) (fun i a => a + f i) n

def power (u : E P) (n : Nat) : E P :=
  Nat.rec (motive := fun _ => E P) (nat 1) (fun _ a => a * u) n

def dif (u v : Nat) : E P := nat (u-v) - nat (v-u)

def scaled (x e : Nat) : E P := divide (dif x (2^44)) (2^e)

def quot (p q e : Nat) : E P := divide (dif p q) (4^e)

def cheb (x : E P) : Nat → E P
  | 0 => nat 1
  | 1 => x
  | n+2 => nat 2 * x * cheb x (n+1) - cheb x n

namespace Dot
open CAP
def packVec (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i old => Nat.add old (Nat.shiftLeft (f i) (Nat.mul 100 i))) n

def dot (n : Nat) (f g : Nat → Nat) : Nat :=
  slot 100 (packVec n f * packVec n (fun r => g (n-1-r))) (n-1)

def seg (nc row o : Nat) : Nat :=
  Nat.land (Nat.shiftRight row (Nat.mul (Nat.mul 45 nc) o)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 45 nc)) 1)

def vec (nc row o r : Nat) : Nat := slot 45 (seg nc row o) r

def bias : Nat := 2^44

def ones : Nat → Nat := fun _ => 1

def pos (n : Nat) (f g : Nat → Nat) : Nat := dot n f g + n * bias * bias

def neg (n : Nat) (f g : Nat → Nat) : Nat := bias * (dot n f ones + dot n ones g)

end Dot

def circ (u v t : E P) : Nat → E P
  | 0 => nat 1
  | 1 => t - u*v
  | n+2 => nat 2 * (t-u*v) * circ u v t (n+1) - (nat 1-u*u) * (nat 1-v*v) * circ u v t n

def legE (t : E P) : Nat → E P
  | 0 => nat 1
  | 1 => t
  | n+2 => divide (nat (2*n+3) * t * legE t (n+1) - nat (n+1) * legE t n) (n+2)

structure Block where
  rank : Nat
  col : Nat → Nat

def mon (P : Params) (d : Nat) : Nat :=
  nth (monoGo P.W (Nat.mul P.W P.k1) (Nat.mul P.W P.k2) (Nat.succ P.d) 1 1 1) d
def squares (P : Params) (eq δ : Nat) (b : Block) : E P where
  pos := sqSum (CAP.mask P.w0 * mon P δ) (2 ^ (P.w0 - 1) * mon P δ) b.col b.rank
  neg := 0
  den := 4 ^ eq
  mass := b.rank * ((nmon δ * 2 ^ (P.w0 - 1)) * (nmon δ * 2 ^ (P.w0 - 1)))
  degree := δ + δ
def modulus (P : Params) : Nat := Nat.shiftLeft 1 (Nat.mul P.W P.slots)

def maskM (P : Params) : Nat := Nat.sub (modulus P) 1

def check (S : Nat) (u : E P) (p n : Nat) : Bool :=
  let k := S / u.den
  Nat.blt 0 S &&
  Nat.beq (k * u.den) S &&
  Nat.ble u.degree P.D &&
  Nat.blt (k * u.mass + (chebSum P p * 3^P.D + chebSum P n * 3^P.D)) (2^(P.W-1)) &&
  Nat.beq (Nat.land (k * u.pos + chebVal P (modulus P) (maskM P) n) (maskM P))
    (Nat.land (k * u.neg + chebVal P (modulus P) (maskM P) p) (maskM P))

structure Shape where
  ns : Nat
  es : Nat
  nk : Nat
  ea : Nat
  nc : Nat
  nz : Nat
  ez : Nat
  ncz : Nat

abbrev Side := Nat × Nat

structure Key where
  x : Side
  y : Side
  z : Side
  px : Nat
  py : Nat
  pz : Nat
  ix : Nat
  iy : Nat
  jx : Nat
  jz : Nat
  ky : Nat
  kz : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def affine (s : Side) (x : E P) : E P :=
  divide (nat s.1 + nat s.2 + dif s.2 s.1 * x) (2 * 10^9) - nat 1

def sh (d : Shape) (p : Nat) (x : E P) :=
  sum d.ns fun a => scaled (CAP.slot 45 p a) d.es * cheb x a

def idx (d : Shape) (m a : Nat) := Nat.add (m * (2*d.nk+1-m) / 2) a

def dotE (n e : Nat) (f g : Nat → Nat) : E P :=
  quot (Dot.pos n f g) (Dot.neg n f g) e

def beta (d : Shape) (f g m : Nat) (x y : E P) : E P :=
  sum (d.nk-m) fun a => sum (d.nk-m) fun b =>
    dotE d.nc d.ea (Dot.vec d.nc f (idx d m a)) (Dot.vec d.nc g (idx d m b)) *
      cheb x a * cheb y b

def root (d : Shape) (f g : Nat) (u v w x y : E P) : E P :=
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
  S : Nat
  cp : Nat
  cn : Nat
  p : Nat
  n : Nat

def discr (u v w : E P) : E P := nat 1 + nat 2*u*v*w - u*u - v*v - w*w

def bonus (P : Params) (e : Nat) (t : Bundle) (u v w : E P) : E P :=
  let sq := squares P e (P.d-1)
  squares P e P.d t.one +
  (nat 1 + X0) * sq t.xlo + (nat 1 - X0) * sq t.xhi +
  (nat 1 + X1) * sq t.ylo + (nat 1 - X1) * sq t.yhi +
  (nat 1 + X2) * sq t.zlo + (nat 1 - X2) * sq t.zhi +
  discr u v w * squares P e (P.d-2) t.det

def Rem.valid (r : Rem) (a : E P) : Bool :=
  check r.S (a - divide (dif r.cp r.cn) r.S) r.p r.n

def Rem.credit (P : Params) (r : Rem) (fl : Nat) : Bool :=
  Nat.ble (fl*r.S + 10^30*(r.cn + chebSum P r.p + chebSum P r.n)) (10^30*r.cp + 2^127*r.S)

def test (P : Params) (d : Shape) (k : Key) (fl : Nat) (t : Bundle) (r : Rem) : Bool :=
  r.credit P fl && r.valid
    (lhs P d k - bonus P d.ea t (affine k.x X0) (affine k.y X1) (affine k.z X2))

def colBlock (w : Nat) (offsets : List Nat) (n bits cd : Nat) : Block :=
  ⟨n, fun i => spreadDot w (CAP.mask w) offsets (Nat.shiftRight cd (Nat.mul i bits)) 0⟩

structure Entry where
  key : Key
  fl : Nat

def Valid (P : Params) (d : Shape) (k : Key) (fl : Nat) : Prop :=
  ∃ b r, test P d k fl b r = true

def Classes (P : Params) (d : Shape) (l : List Entry) : Prop :=
  ∀ e ∈ l, Valid P d e.key e.fl

theorem classes_cons {d : Shape} {k : Key} {fl : Nat} {L : List Entry}
    {b : Bundle} {r : Rem} (h : test P d k fl b r = true) (hs : Classes P d L) :
    Classes P d (⟨k,fl⟩ :: L) :=
  fun e he => (List.mem_cons.mp he).elim (fun hh => hh.symm ▸ (show Valid P d k fl from ⟨b,r,h⟩)) (hs e)

theorem classes_nil (P : Params) (d : Shape) : Classes P d [] := fun _ h => nomatch h

end Thomson18.Labelled.Lite
