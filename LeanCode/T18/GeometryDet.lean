import T18.GeometryBase
import CAP.Enum.ListSound

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace Thomson18.Geometry

set_option maxHeartbeats 1200000

def det (x y z : Point) : ℝ :=
  x 0 * (y 1*z 2 - y 2*z 1) +
  x 1 * (y 2*z 0 - y 0*z 2) +
  x 2 * (y 0*z 1 - y 1*z 0)

def detI (i j k : Label) : ℤ :=
  (table i).x * ((table j).y*(table k).z - (table j).z*(table k).y) +
  (table i).y * ((table j).z*(table k).x - (table j).x*(table k).z) +
  (table i).z * ((table j).x*(table k).y - (table j).y*(table k).x)

theorem Box.sub {r e s f x y : ℝ} {p q : ℤ}
    (h : Box r e x p) (k : Box s f y q) :
    Box (r+s) (e+f) (x-y) (p-q) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem det_bound {x : Configuration} (hc : ∀ i, Cell (x i) (table i))
    (i j k : Label) :
    |10^18 * det (x i) (x j) (x k) - (detI i j k : ℝ)| ≤ 18000000000000 :=
  have u := hc i
  have v := hc j
  have w := hc k
  have hx := u.fst.mul ((v.snd.mul w.thd).sub (v.thd.mul w.snd))
  have hy := u.snd.mul ((v.thd.mul w.fst).sub (v.fst.mul w.thd))
  have hz := u.thd.mul ((v.fst.mul w.snd).sub (v.snd.mul w.fst))
  have h := ((hx.add hy).add hz).err
  by
    unfold det detI
    convert h using 1 <;> ring_nf

theorem cramer (v x a b c : Point) :
    det a b c * ⟪v,x⟫ = det x b c * ⟪v,a⟫ + det x c a * ⟪v,b⟫ + det x a b * ⟪v,c⟫ := by
  simp only [det, inner_xyz]
  ring

def vec (y z : Point) : Point :=
  !₂[y 1*z 2 - y 2*z 1, y 2*z 0 - y 0*z 2, y 0*z 1 - y 1*z 0]

theorem cross_dot (x y z : Point) : ⟪vec y z,x⟫ = det x y z := by
  rw [real_inner_comm, inner_xyz]
  rfl

theorem det_left (x y z : Point) :
    det x y z + det x z x + det x x y = det x y z := by
  unfold det
  ring

theorem det_mid (x y z : Point) :
    det y y z + det y z x + det y x y = det x y z := by
  unfold det
  ring

theorem det_right (x y z : Point) :
    det z y z + det z z x + det z x y = det x y z := by
  unfold det
  ring

theorem positive_support {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90)
    {v : Point} {c : ℝ} (hv : v ≠ 0) (hs : ∀ i, ⟪v,rings a b i⟫ ≤ c) : 0 < c :=
  let u := Real.sqrt (1-a^2)
  have ⟨al,au,_,_⟩ := bound_heights ha hb
  have hu : 0 < u := Real.sqrt_pos.mpr (by nlinarith)
  have H (i : Label) : v 0 * rings a b i 0 + v 1 * rings a b i 1 + v 2 * rings a b i 2 ≤ c :=
    (inner_xyz _ _).symm.trans_le (hs i)
  have hp : v 0 * 0 + v 1 * 0 + v 2 * 1 ≤ c := H 0
  have hq : v 0 * 0 + v 1 * 0 + v 2 * -1 ≤ c := H 1
  have hx : v 0 * u + v 1 * 0 + v 2 * a ≤ c := H 2
  have hy : v 0 * 0 + v 1 * u + v 2 * a ≤ c := H 3
  have hx' : v 0 * -u + v 1 * 0 + v 2 * a ≤ c := H 4
  have hy' : v 0 * 0 + v 1 * -u + v 2 * a ≤ c := H 5
  lt_of_not_ge fun hc =>
    have hz : v 2 = 0 := by linarith only [hp,hq,hc]
    have hza := congrArg (· * a) hz
    have h0 : v 0 = 0 := (mul_eq_zero.mp (by linarith only [hx,hx',hza,hc] : v 0 * u = 0)).resolve_right hu.ne'
    have h1 : v 1 = 0 := (mul_eq_zero.mp (by linarith only [hy,hy',hza,hc] : v 1 * u = 0)).resolve_right hu.ne'
    hv (PiLp.ext fun i => by fin_cases i <;> first | exact h0 | exact h1 | exact hz)

end Thomson18.Geometry

