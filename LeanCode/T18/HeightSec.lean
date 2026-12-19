import T18.HeightDefs
import CAP.Interval.Ball

/-! Second divided differences for functions of the two heights. At p the linear
part is independent of q. The remaining three coefficients may depend on both
p and q. Each algebraic operation transports two exact identities, even for
p = q. The interval coefficients below use CAP.Interval with p = 430. -/

noncomputable section
namespace Thomson18.Height
open CAP.Interval

abbrev Pt := ℝ × ℝ

structure Sec where
  f : Pt → ℝ
  a : Pt → ℝ
  b : Pt → ℝ
  u : Pt → Pt → ℝ
  v : Pt → Pt → ℝ
  l : Pt → Pt → ℝ
  n : Pt → Pt → ℝ
  o : Pt → Pt → ℝ

def prc : ℕ := 430
def bias : ℕ := 2^460
abbrev Ball := ℕ × ℕ × Bool
abbrev Encl := FEnc prc bias
def natBall (v : ℕ) : Ball := (bias + v * 2^prc, 0, true)
theorem nat_good (v : ℕ) : Encl (natBall v) (v : ℝ) := FEnc.of_enc (nat_sound _ _ _)
theorem zero_good : Encl (natBall 0) 0 := by simpa using nat_good 0
theorem one_good : Encl (natBall 1) 1 := by simpa using nat_good 1

structure Bounds where
  f : Ball
  a : Ball
  b : Ball
  u : Ball
  v : Ball
  l : Ball
  n : Ball
  o : Ball
  mf : Ball
  ma : Ball
  mb : Ball
  kf : Ball
  deriving DecidableEq

structure Good (g : Sec) (c : Bounds) : Prop where
  cont : ContinuousOn g.f {p | J p}
  sec : ∀ p, J p → ∀ q, J q →
    g.f q - g.f p = g.u p q * (q.1-p.1) + g.v p q * (q.2-p.2)
  quad : ∀ p, J p → ∀ q, J q →
    g.f q - g.f p = g.a p * (q.1-p.1) + g.b p * (q.2-p.2) +
      g.l p q * (q.1-p.1)^2 + g.n p q * (q.1-p.1)*(q.2-p.2) + g.o p q * (q.2-p.2)^2
  f : ∀ p, J p → Encl c.f (g.f p)
  a : ∀ p, J p → Encl c.a (g.a p)
  b : ∀ p, J p → Encl c.b (g.b p)
  u : ∀ p, J p → ∀ q, J q → Encl c.u (g.u p q)
  v : ∀ p, J p → ∀ q, J q → Encl c.v (g.v p q)
  l : ∀ p, J p → ∀ q, J q → Encl c.l (g.l p q)
  n : ∀ p, J p → ∀ q, J q → Encl c.n (g.n p q)
  o : ∀ p, J p → ∀ q, J q → Encl c.o (g.o p q)
  mf : Encl c.mf (g.f m)
  ma : Encl c.ma (g.a m)
  mb : Encl c.mb (g.b m)
  kf : ∀ p, K p → Encl c.kf (g.f p)

theorem Good.change {g : Sec} {c d : Bounds} (h : Good g c) (he : c = d) : Good g d :=
  he ▸ h

def Sec.nat (v : ℕ) : Sec :=
  ⟨fun _ => v, fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
   fun _ _ => 0, fun _ _ => 0⟩

def Bounds.nat (v : ℕ) : Bounds :=
  ⟨natBall v, natBall 0, natBall 0, natBall 0, natBall 0, natBall 0,
   natBall 0, natBall 0, natBall v, natBall 0, natBall 0, natBall v⟩

theorem good_nat (v : ℕ) : Good (Sec.nat v) (Bounds.nat v) :=
  ⟨continuousOn_const, fun _ _ _ _ => by simp [Sec.nat], fun _ _ _ _ => by simp [Sec.nat],
   fun _ _ => nat_good _, fun _ _ => zero_good, fun _ _ => zero_good,
   fun _ _ _ _ => zero_good, fun _ _ _ _ => zero_good,
   fun _ _ _ _ => zero_good, fun _ _ _ _ => zero_good, fun _ _ _ _ => zero_good,
   nat_good _, zero_good, zero_good, fun _ _ => nat_good _⟩

private theorem inv_sec {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    y⁻¹ - x⁻¹ = (0 - x⁻¹*y⁻¹)*(y-x) := by
  field_simp
  ring

private theorem inv_quad {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    y⁻¹ - x⁻¹ = (0 - x⁻¹*x⁻¹)*(y-x) + (x⁻¹*x⁻¹*y⁻¹)*(y-x)^2 := by
  field_simp
  ring

private theorem sqrt_sec {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    √y - √x = (√x + √y)⁻¹*(y-x) := by
  field_simp
  linear_combination Real.sq_sqrt hy.le - Real.sq_sqrt hx.le

private theorem sqrt_quad {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    √y - √x = (√x + √x)⁻¹*(y-x) +
      (0 - (√x + √x)⁻¹*(√x + √y)⁻¹*(√x + √y)⁻¹)*(y-x)^2 := by
  have e := sqrt_sec hx hy
  have hs : (√x + √x) * (√y - √x) = (y-x) - (√y-√x)^2 := by
    linear_combination Real.sq_sqrt hy.le - Real.sq_sqrt hx.le
  have hs2 := congrArg ((√x + √x)⁻¹ * ·) hs
  rw [inv_mul_cancel_left₀ (by positivity : √x + √x ≠ 0), e] at hs2
  linear_combination e + hs2



def Sec.add (g h : Sec) : Sec :=
  ⟨fun p => (g.f p + h.f p),
   fun p => (g.a p + h.a p),
   fun p => (g.b p + h.b p),
   fun p q => (g.u p q + h.u p q),
   fun p q => (g.v p q + h.v p q),
   fun p q => (g.l p q + h.l p q),
   fun p q => (g.n p q + h.n p q),
   fun p q => (g.o p q + h.o p q)⟩

def Bounds.add (c d : Bounds) : Bounds :=
  ⟨fadd bias (c.f) (d.f),
   fadd bias (c.a) (d.a),
   fadd bias (c.b) (d.b),
   fadd bias (c.u) (d.u),
   fadd bias (c.v) (d.v),
   fadd bias (c.l) (d.l),
   fadd bias (c.n) (d.n),
   fadd bias (c.o) (d.o),
   fadd bias (c.mf) (d.mf),
   fadd bias (c.ma) (d.ma),
   fadd bias (c.mb) (d.mb),
   fadd bias (c.kf) (d.kf)⟩

theorem Good.add {g h : Sec} {c d : Bounds} (hg : Good g c) (hh : Good h d) :
    Good (Sec.add g h) (Bounds.add c d) := by
  refine ⟨hg.cont.add hh.cont,
    ?_,
    ?_,
    fun p hp => fadd_sound (hg.f p hp) (hh.f p hp),
    fun p hp => fadd_sound (hg.a p hp) (hh.a p hp),
    fun p hp => fadd_sound (hg.b p hp) (hh.b p hp),
    fun p hp q hq => fadd_sound (hg.u p hp q hq) (hh.u p hp q hq),
    fun p hp q hq => fadd_sound (hg.v p hp q hq) (hh.v p hp q hq),
    fun p hp q hq => fadd_sound (hg.l p hp q hq) (hh.l p hp q hq),
    fun p hp q hq => fadd_sound (hg.n p hp q hq) (hh.n p hp q hq),
    fun p hp q hq => fadd_sound (hg.o p hp q hq) (hh.o p hp q hq),
    fadd_sound (hg.mf) (hh.mf),
    fadd_sound (hg.ma) (hh.ma),
    fadd_sound (hg.mb) (hh.mb),
    fun p hp => fadd_sound (hg.kf p hp) (hh.kf p hp)⟩
  · intro p hp q hq
    simp only [Sec.add]
    linear_combination hg.sec p hp q hq + hh.sec p hp q hq
  · intro p hp q hq
    simp only [Sec.add]
    linear_combination hg.quad p hp q hq + hh.quad p hp q hq

def Sec.sub (g h : Sec) : Sec :=
  ⟨fun p => (g.f p - h.f p),
   fun p => (g.a p - h.a p),
   fun p => (g.b p - h.b p),
   fun p q => (g.u p q - h.u p q),
   fun p q => (g.v p q - h.v p q),
   fun p q => (g.l p q - h.l p q),
   fun p q => (g.n p q - h.n p q),
   fun p q => (g.o p q - h.o p q)⟩

def Bounds.sub (c d : Bounds) : Bounds :=
  ⟨fsub bias (c.f) (d.f),
   fsub bias (c.a) (d.a),
   fsub bias (c.b) (d.b),
   fsub bias (c.u) (d.u),
   fsub bias (c.v) (d.v),
   fsub bias (c.l) (d.l),
   fsub bias (c.n) (d.n),
   fsub bias (c.o) (d.o),
   fsub bias (c.mf) (d.mf),
   fsub bias (c.ma) (d.ma),
   fsub bias (c.mb) (d.mb),
   fsub bias (c.kf) (d.kf)⟩

theorem Good.sub {g h : Sec} {c d : Bounds} (hg : Good g c) (hh : Good h d) :
    Good (Sec.sub g h) (Bounds.sub c d) := by
  refine ⟨hg.cont.sub hh.cont,
    ?_,
    ?_,
    fun p hp => fsub_sound (hg.f p hp) (hh.f p hp),
    fun p hp => fsub_sound (hg.a p hp) (hh.a p hp),
    fun p hp => fsub_sound (hg.b p hp) (hh.b p hp),
    fun p hp q hq => fsub_sound (hg.u p hp q hq) (hh.u p hp q hq),
    fun p hp q hq => fsub_sound (hg.v p hp q hq) (hh.v p hp q hq),
    fun p hp q hq => fsub_sound (hg.l p hp q hq) (hh.l p hp q hq),
    fun p hp q hq => fsub_sound (hg.n p hp q hq) (hh.n p hp q hq),
    fun p hp q hq => fsub_sound (hg.o p hp q hq) (hh.o p hp q hq),
    fsub_sound (hg.mf) (hh.mf),
    fsub_sound (hg.ma) (hh.ma),
    fsub_sound (hg.mb) (hh.mb),
    fun p hp => fsub_sound (hg.kf p hp) (hh.kf p hp)⟩
  · intro p hp q hq
    simp only [Sec.sub]
    linear_combination hg.sec p hp q hq - hh.sec p hp q hq
  · intro p hp q hq
    simp only [Sec.sub]
    linear_combination hg.quad p hp q hq - hh.quad p hp q hq

def Sec.mul (g h : Sec) : Sec :=
  ⟨fun p => (g.f p * h.f p),
   fun p => ((g.a p * h.f p) + (g.f p * h.a p)),
   fun p => ((g.b p * h.f p) + (g.f p * h.b p)),
   fun p q => ((g.u p q * h.f q) + (g.f p * h.u p q)),
   fun p q => ((g.v p q * h.f q) + (g.f p * h.v p q)),
   fun p q => (((g.l p q * h.f p) + (g.f p * h.l p q)) + (g.u p q * h.u p q)),
   fun p q => ((((g.n p q * h.f p) + (g.f p * h.n p q)) + (g.u p q * h.v p q)) + (g.v p q * h.u p q)),
   fun p q => (((g.o p q * h.f p) + (g.f p * h.o p q)) + (g.v p q * h.v p q))⟩

def Bounds.mul (c d : Bounds) : Bounds :=
  ⟨fmul prc bias (c.f) (d.f),
   fadd bias (fmul prc bias (c.a) (d.f)) (fmul prc bias (c.f) (d.a)),
   fadd bias (fmul prc bias (c.b) (d.f)) (fmul prc bias (c.f) (d.b)),
   fadd bias (fmul prc bias (c.u) (d.f)) (fmul prc bias (c.f) (d.u)),
   fadd bias (fmul prc bias (c.v) (d.f)) (fmul prc bias (c.f) (d.v)),
   fadd bias (fadd bias (fmul prc bias (c.l) (d.f)) (fmul prc bias (c.f) (d.l))) (fmul prc bias (c.u) (d.u)),
   fadd bias (fadd bias (fadd bias (fmul prc bias (c.n) (d.f)) (fmul prc bias (c.f) (d.n))) (fmul prc bias (c.u) (d.v))) (fmul prc bias (c.v) (d.u)),
   fadd bias (fadd bias (fmul prc bias (c.o) (d.f)) (fmul prc bias (c.f) (d.o))) (fmul prc bias (c.v) (d.v)),
   fmul prc bias (c.mf) (d.mf),
   fadd bias (fmul prc bias (c.ma) (d.mf)) (fmul prc bias (c.mf) (d.ma)),
   fadd bias (fmul prc bias (c.mb) (d.mf)) (fmul prc bias (c.mf) (d.mb)),
   fmul prc bias (c.kf) (d.kf)⟩

theorem Good.mul {g h : Sec} {c d : Bounds} (hg : Good g c) (hh : Good h d) :
    Good (Sec.mul g h) (Bounds.mul c d) := by
  refine ⟨hg.cont.mul hh.cont,
    ?_,
    ?_,
    fun p hp => fmul_sound (hg.f p hp) (hh.f p hp),
    fun p hp => fadd_sound (fmul_sound (hg.a p hp) (hh.f p hp)) (fmul_sound (hg.f p hp) (hh.a p hp)),
    fun p hp => fadd_sound (fmul_sound (hg.b p hp) (hh.f p hp)) (fmul_sound (hg.f p hp) (hh.b p hp)),
    fun p hp q hq => fadd_sound (fmul_sound (hg.u p hp q hq) (hh.f q hq)) (fmul_sound (hg.f p hp) (hh.u p hp q hq)),
    fun p hp q hq => fadd_sound (fmul_sound (hg.v p hp q hq) (hh.f q hq)) (fmul_sound (hg.f p hp) (hh.v p hp q hq)),
    fun p hp q hq => fadd_sound (fadd_sound (fmul_sound (hg.l p hp q hq) (hh.f p hp)) (fmul_sound (hg.f p hp) (hh.l p hp q hq))) (fmul_sound (hg.u p hp q hq) (hh.u p hp q hq)),
    fun p hp q hq => fadd_sound (fadd_sound (fadd_sound (fmul_sound (hg.n p hp q hq) (hh.f p hp)) (fmul_sound (hg.f p hp) (hh.n p hp q hq))) (fmul_sound (hg.u p hp q hq) (hh.v p hp q hq))) (fmul_sound (hg.v p hp q hq) (hh.u p hp q hq)),
    fun p hp q hq => fadd_sound (fadd_sound (fmul_sound (hg.o p hp q hq) (hh.f p hp)) (fmul_sound (hg.f p hp) (hh.o p hp q hq))) (fmul_sound (hg.v p hp q hq) (hh.v p hp q hq)),
    fmul_sound (hg.mf) (hh.mf),
    fadd_sound (fmul_sound (hg.ma) (hh.mf)) (fmul_sound (hg.mf) (hh.ma)),
    fadd_sound (fmul_sound (hg.mb) (hh.mf)) (fmul_sound (hg.mf) (hh.mb)),
    fun p hp => fmul_sound (hg.kf p hp) (hh.kf p hp)⟩
  · intro p hp q hq
    simp only [Sec.mul]
    linear_combination h.f q * hg.sec p hp q hq + g.f p * hh.sec p hp q hq
  · intro p hp q hq
    simp only [Sec.mul]
    linear_combination h.f p * hg.quad p hp q hq + g.f p * hh.quad p hp q hq +
      (h.f q - h.f p) * hg.sec p hp q hq +
      (g.u p q * (q.1-p.1) + g.v p q * (q.2-p.2)) * hh.sec p hp q hq

def Sec.inv (g : Sec) : Sec :=
  ⟨fun p => (g.f p)⁻¹,
   fun p => ((0 - ((g.f p)⁻¹ * (g.f p)⁻¹)) * g.a p),
   fun p => ((0 - ((g.f p)⁻¹ * (g.f p)⁻¹)) * g.b p),
   fun p q => ((0 - ((g.f p)⁻¹ * (g.f q)⁻¹)) * g.u p q),
   fun p q => ((0 - ((g.f p)⁻¹ * (g.f q)⁻¹)) * g.v p q),
   fun p q => (((0 - ((g.f p)⁻¹ * (g.f p)⁻¹)) * g.l p q) + ((((g.f p)⁻¹ * (g.f p)⁻¹) * (g.f q)⁻¹) * (g.u p q * g.u p q))),
   fun p q => (((0 - ((g.f p)⁻¹ * (g.f p)⁻¹)) * g.n p q) + ((((g.f p)⁻¹ * (g.f p)⁻¹) * (g.f q)⁻¹) * ((g.u p q * g.v p q) + (g.v p q * g.u p q)))),
   fun p q => (((0 - ((g.f p)⁻¹ * (g.f p)⁻¹)) * g.o p q) + ((((g.f p)⁻¹ * (g.f p)⁻¹) * (g.f q)⁻¹) * (g.v p q * g.v p q)))⟩

def Bounds.inv (c : Bounds) : Bounds :=
  ⟨finv prc bias (c.f),
   fmul prc bias (fsub bias (natBall 0) (fmul prc bias (finv prc bias (c.f)) (finv prc bias (c.f)))) (c.a),
   fmul prc bias (fsub bias (natBall 0) (fmul prc bias (finv prc bias (c.f)) (finv prc bias (c.f)))) (c.b),
   fmul prc bias (fsub bias (natBall 0) (fmul prc bias (finv prc bias (c.f)) (finv prc bias (c.f)))) (c.u),
   fmul prc bias (fsub bias (natBall 0) (fmul prc bias (finv prc bias (c.f)) (finv prc bias (c.f)))) (c.v),
   fadd bias (fmul prc bias (fsub bias (natBall 0) (fmul prc bias (finv prc bias (c.f)) (finv prc bias (c.f)))) (c.l)) (fmul prc bias (fmul prc bias (fmul prc bias (finv prc bias (c.f)) (finv prc bias (c.f))) (finv prc bias (c.f))) (fmul prc bias (c.u) (c.u))),
   fadd bias (fmul prc bias (fsub bias (natBall 0) (fmul prc bias (finv prc bias (c.f)) (finv prc bias (c.f)))) (c.n)) (fmul prc bias (fmul prc bias (fmul prc bias (finv prc bias (c.f)) (finv prc bias (c.f))) (finv prc bias (c.f))) (fadd bias (fmul prc bias (c.u) (c.v)) (fmul prc bias (c.v) (c.u)))),
   fadd bias (fmul prc bias (fsub bias (natBall 0) (fmul prc bias (finv prc bias (c.f)) (finv prc bias (c.f)))) (c.o)) (fmul prc bias (fmul prc bias (fmul prc bias (finv prc bias (c.f)) (finv prc bias (c.f))) (finv prc bias (c.f))) (fmul prc bias (c.v) (c.v))),
   finv prc bias (c.mf),
   fmul prc bias (fsub bias (natBall 0) (fmul prc bias (finv prc bias (c.mf)) (finv prc bias (c.mf)))) (c.ma),
   fmul prc bias (fsub bias (natBall 0) (fmul prc bias (finv prc bias (c.mf)) (finv prc bias (c.mf)))) (c.mb),
   finv prc bias (c.kf)⟩

theorem Good.inv {g : Sec} {c : Bounds} (hg : Good g c)
    (hflag : (finv prc bias c.f).2.2 = true) :
    Good (Sec.inv g) (Bounds.inv c) := by
  have sign : ∀ p, J p → g.f p ≠ 0 := fun p hp => finv_ne_zero (hg.f p hp) hflag
  refine ⟨hg.cont.inv₀ sign,
    ?_,
    ?_,
    fun p hp => finv_sound (hg.f p hp),
    fun p hp => fmul_sound (fsub_sound (zero_good) (fmul_sound (finv_sound (hg.f p hp)) (finv_sound (hg.f p hp)))) (hg.a p hp),
    fun p hp => fmul_sound (fsub_sound (zero_good) (fmul_sound (finv_sound (hg.f p hp)) (finv_sound (hg.f p hp)))) (hg.b p hp),
    fun p hp q hq => fmul_sound (fsub_sound (zero_good) (fmul_sound (finv_sound (hg.f p hp)) (finv_sound (hg.f q hq)))) (hg.u p hp q hq),
    fun p hp q hq => fmul_sound (fsub_sound (zero_good) (fmul_sound (finv_sound (hg.f p hp)) (finv_sound (hg.f q hq)))) (hg.v p hp q hq),
    fun p hp q hq => fadd_sound (fmul_sound (fsub_sound (zero_good) (fmul_sound (finv_sound (hg.f p hp)) (finv_sound (hg.f p hp)))) (hg.l p hp q hq)) (fmul_sound (fmul_sound (fmul_sound (finv_sound (hg.f p hp)) (finv_sound (hg.f p hp))) (finv_sound (hg.f q hq))) (fmul_sound (hg.u p hp q hq) (hg.u p hp q hq))),
    fun p hp q hq => fadd_sound (fmul_sound (fsub_sound (zero_good) (fmul_sound (finv_sound (hg.f p hp)) (finv_sound (hg.f p hp)))) (hg.n p hp q hq)) (fmul_sound (fmul_sound (fmul_sound (finv_sound (hg.f p hp)) (finv_sound (hg.f p hp))) (finv_sound (hg.f q hq))) (fadd_sound (fmul_sound (hg.u p hp q hq) (hg.v p hp q hq)) (fmul_sound (hg.v p hp q hq) (hg.u p hp q hq)))),
    fun p hp q hq => fadd_sound (fmul_sound (fsub_sound (zero_good) (fmul_sound (finv_sound (hg.f p hp)) (finv_sound (hg.f p hp)))) (hg.o p hp q hq)) (fmul_sound (fmul_sound (fmul_sound (finv_sound (hg.f p hp)) (finv_sound (hg.f p hp))) (finv_sound (hg.f q hq))) (fmul_sound (hg.v p hp q hq) (hg.v p hp q hq))),
    finv_sound (hg.mf),
    fmul_sound (fsub_sound (zero_good) (fmul_sound (finv_sound (hg.mf)) (finv_sound (hg.mf)))) (hg.ma),
    fmul_sound (fsub_sound (zero_good) (fmul_sound (finv_sound (hg.mf)) (finv_sound (hg.mf)))) (hg.mb),
    fun p hp => finv_sound (hg.kf p hp)⟩
  · intro p hp q hq
    simp only [Sec.inv]
    rw [inv_sec (sign p hp) (sign q hq), hg.sec p hp q hq]
    ring
  · intro p hp q hq
    simp only [Sec.inv]
    rw [inv_quad (sign p hp) (sign q hq)]
    linear_combination (0 - (g.f p)⁻¹ * (g.f p)⁻¹) * hg.quad p hp q hq +
      (g.f p)⁻¹ * (g.f p)⁻¹ * (g.f q)⁻¹ *
      (g.f q - g.f p + (g.u p q * (q.1-p.1) + g.v p q * (q.2-p.2))) * hg.sec p hp q hq

def Sec.sqrt (g : Sec) : Sec :=
  ⟨fun p => Real.sqrt (g.f p),
   fun p => (((Real.sqrt (g.f p) + Real.sqrt (g.f p)))⁻¹ * g.a p),
   fun p => (((Real.sqrt (g.f p) + Real.sqrt (g.f p)))⁻¹ * g.b p),
   fun p q => (((Real.sqrt (g.f p) + Real.sqrt (g.f q)))⁻¹ * g.u p q),
   fun p q => (((Real.sqrt (g.f p) + Real.sqrt (g.f q)))⁻¹ * g.v p q),
   fun p q => ((((Real.sqrt (g.f p) + Real.sqrt (g.f p)))⁻¹ * g.l p q) + ((0 - ((((Real.sqrt (g.f p) + Real.sqrt (g.f p)))⁻¹ * ((Real.sqrt (g.f p) + Real.sqrt (g.f q)))⁻¹) * ((Real.sqrt (g.f p) + Real.sqrt (g.f q)))⁻¹)) * (g.u p q * g.u p q))),
   fun p q => ((((Real.sqrt (g.f p) + Real.sqrt (g.f p)))⁻¹ * g.n p q) + ((0 - ((((Real.sqrt (g.f p) + Real.sqrt (g.f p)))⁻¹ * ((Real.sqrt (g.f p) + Real.sqrt (g.f q)))⁻¹) * ((Real.sqrt (g.f p) + Real.sqrt (g.f q)))⁻¹)) * ((g.u p q * g.v p q) + (g.v p q * g.u p q)))),
   fun p q => ((((Real.sqrt (g.f p) + Real.sqrt (g.f p)))⁻¹ * g.o p q) + ((0 - ((((Real.sqrt (g.f p) + Real.sqrt (g.f p)))⁻¹ * ((Real.sqrt (g.f p) + Real.sqrt (g.f q)))⁻¹) * ((Real.sqrt (g.f p) + Real.sqrt (g.f q)))⁻¹)) * (g.v p q * g.v p q)))⟩

def Bounds.sqrt (c : Bounds) (t tm tk : ℕ) : Bounds :=
  ⟨fsqrt prc bias (c.f) t,
   fmul prc bias (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t))) (c.a),
   fmul prc bias (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t))) (c.b),
   fmul prc bias (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t))) (c.u),
   fmul prc bias (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t))) (c.v),
   fadd bias (fmul prc bias (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t))) (c.l)) (fmul prc bias (fsub bias (natBall 0) (fmul prc bias (fmul prc bias (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t))) (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t)))) (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t))))) (fmul prc bias (c.u) (c.u))),
   fadd bias (fmul prc bias (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t))) (c.n)) (fmul prc bias (fsub bias (natBall 0) (fmul prc bias (fmul prc bias (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t))) (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t)))) (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t))))) (fadd bias (fmul prc bias (c.u) (c.v)) (fmul prc bias (c.v) (c.u)))),
   fadd bias (fmul prc bias (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t))) (c.o)) (fmul prc bias (fsub bias (natBall 0) (fmul prc bias (fmul prc bias (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t))) (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t)))) (finv prc bias (fadd bias (fsqrt prc bias (c.f) t) (fsqrt prc bias (c.f) t))))) (fmul prc bias (c.v) (c.v))),
   fsqrt prc bias (c.mf) tm,
   fmul prc bias (finv prc bias (fadd bias (fsqrt prc bias (c.mf) tm) (fsqrt prc bias (c.mf) tm))) (c.ma),
   fmul prc bias (finv prc bias (fadd bias (fsqrt prc bias (c.mf) tm) (fsqrt prc bias (c.mf) tm))) (c.mb),
   fsqrt prc bias (c.kf) tk⟩

theorem Good.sqrt {g : Sec} {c : Bounds} (hg : Good g c) (t tm tk : ℕ)
    (hflag : (fsqrt prc bias c.f t).2.2 = true) :
    Good (Sec.sqrt g) (Bounds.sqrt c t tm tk) := by
  have sign : ∀ p, J p → 0 < g.f p := fun p hp => fsqrt_pos (hg.f p hp) hflag
  refine ⟨hg.cont.sqrt,
    ?_,
    ?_,
    fun p hp => fsqrt_sound (t := t) (hg.f p hp),
    fun p hp => fmul_sound (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f p hp)))) (hg.a p hp),
    fun p hp => fmul_sound (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f p hp)))) (hg.b p hp),
    fun p hp q hq => fmul_sound (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f q hq)))) (hg.u p hp q hq),
    fun p hp q hq => fmul_sound (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f q hq)))) (hg.v p hp q hq),
    fun p hp q hq => fadd_sound (fmul_sound (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f p hp)))) (hg.l p hp q hq)) (fmul_sound (fsub_sound (zero_good) (fmul_sound (fmul_sound (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f p hp)))) (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f q hq))))) (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f q hq)))))) (fmul_sound (hg.u p hp q hq) (hg.u p hp q hq))),
    fun p hp q hq => fadd_sound (fmul_sound (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f p hp)))) (hg.n p hp q hq)) (fmul_sound (fsub_sound (zero_good) (fmul_sound (fmul_sound (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f p hp)))) (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f q hq))))) (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f q hq)))))) (fadd_sound (fmul_sound (hg.u p hp q hq) (hg.v p hp q hq)) (fmul_sound (hg.v p hp q hq) (hg.u p hp q hq)))),
    fun p hp q hq => fadd_sound (fmul_sound (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f p hp)))) (hg.o p hp q hq)) (fmul_sound (fsub_sound (zero_good) (fmul_sound (fmul_sound (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f p hp)))) (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f q hq))))) (finv_sound (fadd_sound (fsqrt_sound (t := t) (hg.f p hp)) (fsqrt_sound (t := t) (hg.f q hq)))))) (fmul_sound (hg.v p hp q hq) (hg.v p hp q hq))),
    fsqrt_sound (t := tm) (hg.mf),
    fmul_sound (finv_sound (fadd_sound (fsqrt_sound (t := tm) (hg.mf)) (fsqrt_sound (t := tm) (hg.mf)))) (hg.ma),
    fmul_sound (finv_sound (fadd_sound (fsqrt_sound (t := tm) (hg.mf)) (fsqrt_sound (t := tm) (hg.mf)))) (hg.mb),
    fun p hp => fsqrt_sound (t := tk) (hg.kf p hp)⟩
  · intro p hp q hq
    simp only [Sec.sqrt]
    rw [sqrt_sec (sign p hp) (sign q hq), hg.sec p hp q hq]
    ring
  · intro p hp q hq
    simp only [Sec.sqrt]
    rw [sqrt_quad (sign p hp) (sign q hq)]
    linear_combination (√(g.f p) + √(g.f p))⁻¹ * hg.quad p hp q hq +
      (0 - (√(g.f p) + √(g.f p))⁻¹ * (√(g.f p) + √(g.f q))⁻¹ * (√(g.f p) + √(g.f q))⁻¹) *
      (g.f q - g.f p + (g.u p q * (q.1-p.1) + g.v p q * (q.2-p.2))) * hg.sec p hp q hq
end Thomson18.Height
