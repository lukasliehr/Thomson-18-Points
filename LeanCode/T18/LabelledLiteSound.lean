import T18.LabelledLite
import T18.LabelledKey

/-! Erasing proof fields before running the arithmetic does not change
any acceptance bit. The Kronecker comparison and Gram proof are reused. -/
noncomputable section
namespace Thomson18.Labelled.Lite
open CAP.Wsos

def Shape.full (d : Shape) : K.Shape := ⟨d.ns,d.es,d.nk,d.ea,d.nc,d.nz,d.ez,d.ncz⟩
def Key.full (k : Key) : K.Key :=
  ⟨k.x,k.y,k.z,k.px,k.py,k.pz,k.ix,k.iy,k.jx,k.jz,k.ky,k.kz⟩
def Block.full (b : Block) : K.Block := ⟨b.rank,b.col⟩
def Bundle.full (t : Bundle) : K.Bundle :=
  ⟨t.one.full,t.xlo.full,t.xhi.full,t.ylo.full,t.yhi.full,t.zlo.full,t.zhi.full,t.det.full⟩
def Rem.full (r : Rem) : K.Rem := ⟨r.S,r.cp,r.cn,r.p,r.n⟩
def Entry.full (e : Entry) : K.Entry := ⟨e.key.full,e.fl⟩

variable {P : Params}

def erase (a : K.E P) : E P := ⟨a.pos,a.neg,a.den,a.mass,a.degree⟩

theorem e_nat (n : ℕ) : erase (K.nat n : K.E P) = nat n := rfl
theorem e_add (a b : K.E P) : erase (a+b) = erase a + erase b := rfl
theorem e_sub (a b : K.E P) : erase (a-b) = erase a - erase b := rfl
theorem e_mul (a b : K.E P) : erase (a*b) = erase a * erase b := rfl
theorem e_div (a : K.E P) (n : ℕ) : erase (K.divide a n) = divide (erase a) n := rfl
theorem e_sum (f : ℕ → K.E P) : ∀ n, erase (K.sum n f) = sum n (fun a => erase (f a))
  | 0 => rfl
  | n+1 => congrArg (· + erase (f n)) (e_sum f n)
theorem e_cheb (a : K.E P) : ∀ n, erase (K.cheb a n) = cheb (erase a) n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by rw [K.cheb,cheb,e_sub,e_mul,e_mul,e_nat,e_cheb a n,e_cheb a (n+1)]

theorem e_circ (u v w : K.E P) :
    ∀ n, erase (K.circ u v w n) = circ (erase u) (erase v) (erase w) n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [K.circ,circ]
    simp only [e_mul,e_sub,e_nat,e_circ u v w n,e_circ u v w (n+1)]

set_option maxRecDepth 8192

theorem e_dif (x y : ℕ) : erase (K.dif x y : K.E P) = dif x y :=
  by rw [K.dif,dif,e_sub,e_nat,e_nat]

theorem e_scaled (x e : ℕ) : erase (K.scaled x e : K.E P) = scaled x e :=
  by rw [K.scaled,scaled,e_div,e_dif]

theorem e_sh (d : Shape) (p : ℕ) (x : K.E P) :
    erase (K.sh d.full p x) = sh d p (erase x) := by
  simp only [K.sh,sh,e_sum,e_mul,e_cheb,e_scaled,Shape.full]

theorem e_beta (d : Shape) (f g m : ℕ) (x y : K.E P) :
    erase (K.beta d.full f g m x y) = beta d f g m (erase x) (erase y) := by
  simp only [K.beta,beta,e_sum,e_mul,e_cheb]
  rfl

theorem e_root (d : Shape) (f g : ℕ) (u v w x y : K.E P) :
    erase (K.root d.full f g u v w x y) =
      root d f g (erase u) (erase v) (erase w) (erase x) (erase y) := by
  simp only [K.root,root,e_sum,e_mul,e_beta,e_circ]
  rfl

theorem e_lhs (P : Params) (d : Shape) (k : Key) :
    erase (K.lhs P d.full k.full) = lhs P d k := by
  simp only [K.lhs,lhs,e_add,e_sub,e_mul,e_sh,e_root]
  rfl

theorem e_sq (hp : K.Fit P) (e a : ℕ) (ha : a ≤ P.d) (b : K.Block) :
    erase (K.squares hp e a ha b) = squares P e a ⟨b.rank,b.col⟩ := rfl

theorem e_bonus (hp : K.Fit P) (e : ℕ) (b : Bundle) (u v w : K.E P) :
    erase (K.bonus hp e b.full u v w) = bonus P e b (erase u) (erase v) (erase w) := by
  simp only [K.bonus,bonus,e_add,e_sub,e_mul,e_sq]
  rfl

theorem e_rem (r : Rem) (a : K.E P) : r.full.valid a = r.valid (erase a) := rfl

theorem test_eq (hp : K.Fit P) (d : Shape) (k : Key) (fl : ℕ) (b : Bundle) (r : Rem) :
    K.test hp d.full k.full fl b.full r.full = test P d k fl b r := by
  rw [K.test,test,e_rem,e_sub,e_lhs,e_bonus]
  rfl

theorem transfer {d : Shape} {l : List Entry} (hp : K.Fit P) (hd : K.Valid d.full)
    (h : Classes P d l) : K.Classes d.full (l.map Entry.full) :=
  fun _ he =>
    let ⟨e,hi,eq⟩ := List.mem_map.mp he
    let ⟨b,r,hr⟩ := h e hi
    eq ▸ (show K.Entry.ok d.full e.full from
      K.claim hd ((test_eq hp d e.key e.fl b r).trans hr))

end Thomson18.Labelled.Lite
