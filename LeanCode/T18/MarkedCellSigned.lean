import T18.MarkedCellBall

/-! # Signed common and noncommon tests on a dyadic chord box -/
namespace Thomson18.Marked.Cell
open CAP.Interval
noncomputable section

def rWeight (b i : Nat) := if Nat.beq i (Nat.sub 13 b) then s (k 0) (k 1) else k 0
def iWeight (b i : Nat) := if Nat.beq i (Nat.succ (Nat.sub 13 b)) then s (k 0) (k 1) else k 0
def rc (D : Endpoint) (b : Nat) (u : I) := form D b (rWeight b) (basisB b u)
def ic (D : Endpoint) (b : Nat) (u : I) := form D b (iWeight b) (basisB b u)
def tailB (D : Endpoint) (b : Nat) :=
  a (form D b (rWeight b) (rWeight b)) (form D b (iWeight b) (iWeight b))

def determinant (u v w : I) :=
  s (s (s (a (k 1) (m (m (m (k 2) u) v) w)) (sq u)) (sq v)) (sq w)
def scale (D : Endpoint) := d (k D.slope) (k 1000000000000000)
def powersB (r D : I) : Nat → I × I :=
  Nat.rec (motive := fun _ => I × I) (k 1,k 0)
    (fun _ t => (s (m r t.1) (m D t.2), a t.1 (m r t.2)))
def realTerm (D : Endpoint) (t u v δ : I) (b : Nat) :=
  m (rc D b u) (m (pw (scale D) b) (powersB (s v (m t u)) δ b).1)
def imagTerm (D : Endpoint) (t u v δ : I) (b : Nat) :=
  m (ic D b u) (m (pw (scale D) b) (powersB (s v (m t u)) δ b).2)
def mutualB (D : Endpoint) (t : I) :=
  let w := s (k 1) (sq t)
  d (a (m (k 4) (sum 13 fun b => m (rc D b t) (pw (m (scale D) w) b)))
       (m (k 2) (sum 13 fun b => m (tailB D b) (pw (m (sq (scale D)) w) b)))) (k 16)
def P (D : Endpoint) (x y z e : I) :=
  let t := dotB x
  let u := dotB y
  let v := dotB z
  let S := cb (m (m x y) z)
  let δ := determinant u v t
  let l := m (split52 D.opening)
    (a (a (m (cb (m x z)) (s v (m t u))) (m (cb (m x y)) (s u (m t v))))
      (d (m (m (a (k 1) t) (sq x)) (cb (m y z))) (k 16)))
  let c := m (m S (split52 D.charge)) (s e (d (k D.common) (k 16)))
  let h := a (a (a (plain D x y z) (d (m S (m (k 816) (split52 D.tau))) (k 16))) l) c
  s (s (s h (m (m (k 2) S) (sum 13 (realTerm D t u v δ))))
    (m (m (k 2) S) (sum 13 (realTerm D t v u δ)))) (m S (mutualB D t))
def Q (D : Endpoint) (x y z : I) :=
  let t := dotB x
  let u := dotB y
  let v := dotB z
  let S := cb (m (m x y) z)
  let δ := determinant u v t
  let n := m (m (split52 D.normal) (scale D)) (a (cb (m x z)) (cb (m x y)))
  s (s n (m (m (k 2) S) (sum 13 (imagTerm D t u v δ))))
    (m (m (k 2) S) (sum 13 (imagTerm D t v u δ)))
def knot (D : Endpoint) := d (int D.knot) (k 100)
def mix (D E : Endpoint) (t u v : I) :=
  d (a (m (s (knot E) t) u) (m (s t (knot D)) v)) (s (knot E) (knot D))
def signed (D E : Endpoint) (x y z σ e : I) (root : Nat) :=
  let t := dotB x
  a (mix D E t (P D x y z e) (P E x y z e))
    (m (m σ (mix D E t (Q D x y z) (Q E x y z)))
      (fsqrt 100 bias (determinant (dotB y) (dotB z) t) root))

structure Box where
  x : Nat
  y : Nat
  z : Nat
  width : Nat
  root : Nat
def ordinaryBox (D : Endpoint) (b : Box) :=
  ok (plain D (radius b.x b.width) (radius b.y b.width) (radius b.z b.width))
def markedBox (D E : Endpoint) (common : Bool) (b : Box) :=
  ok (signed D E (radius b.x b.width) (radius b.y b.width) (radius b.z b.width)
    (if common then k 1 else radius 0 100) (if common then k 1 else k 0) b.root)

end
end Thomson18.Marked.Cell

