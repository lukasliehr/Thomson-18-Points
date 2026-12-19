import T18.MarkedReduced

/-! The literal real and imaginary recurrence used by marked.py.
No branch of complex square root enters the calculation. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section


def powers (a D : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 =>
    let p := powers a D n
    (a*p.1-D*p.2, p.1+a*p.2)

theorem powers_spec (a z : ℝ) {D : ℝ} (hz : z^2 = D) : ∀ n,
    let p := powers a D n
    (⟨a,z⟩:ℂ)^n = ⟨p.1,z*p.2⟩
  | 0 => by simp [powers]; rfl
  | n+1 => by
    rw [pow_succ, powers_spec a z hz n]
    apply Complex.ext
    · simp only [powers, Complex.mul_re]; rw [← hz]; ring
    · simp only [powers, Complex.mul_im]; ring

def extra (k : Fin 13) (x : Ix k) : ℂ :=
  if x.val = 13-k.val then -1 else if x.val = 13-k.val+1 then -Complex.I else 0

def rslot (k : Fin 13) (x : Ix k) : ℝ := (extra k x).re
def islot (k : Fin 13) (x : Ix k) : ℝ := (extra k x).im

def RC (r : Fin 19) (k : Fin 13) (u : ℝ) := bil r k (rslot k) (basis k u)
def IC (r : Fin 19) (k : Fin 13) (u : ℝ) := bil r k (islot k) (basis k u)
def tail (r : Fin 19) (k : Fin 13) :=
  bil r k (rslot k) (rslot k) + bil r k (islot k) (islot k)

private theorem extra_eq (r : Fin 19) (k : Fin 13) (t : ℝ) (x : Ix k) :
    extraRow r k t x = extra k x * ((d₀ r * rad t)^k.val : ℝ) := by
  simp only [extraRow,extra]
  split_ifs <;> ring

private theorem scaled (r : Fin 19) (k : Fin 13) (t u : ℝ) (z : ℂ) :
    extended r k t (topRow k u z) =
      RC r k u * (((d₀ r * rad t)^k.val) * (z^k.val).re) +
      IC r k u * (((d₀ r * rad t)^k.val) * (z^k.val).im) := by
  simp only [extended,extra_eq,topRow,Complex.re_mul_ofReal,Complex.im_mul_ofReal,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,bil_scale,RC,IC]
  rfl

private theorem rad_sq {t : ℝ} (ht : 0 < rad t) : rad t ^ 2 = 1-t^2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp ht).le

theorem constant_eq (r : Fin 19) {t : ℝ} (ht : 0 < rad t) :
    constant r t = ∑ k, tail r k * ((d₀ r)^2 * (1-t^2))^k.val :=
  sum_congr rfl fun k _ =>
    let h : ((d₀ r * rad t)^k.val)*((d₀ r * rad t)^k.val) =
        ((d₀ r)^2 * (1-t^2))^k.val := by rw [← mul_pow,← sq,mul_pow,rad_sq ht]
    by
      simp only [extended, extra_eq, Complex.re_mul_ofReal, Complex.im_mul_ofReal,
        bil_scale, h, tail, add_mul]
      rfl

theorem mutual_eq (r : Fin 19) {t : ℝ} (ht : 0 < rad t) :
    linear r t t ⟨rad t,0⟩ = ∑ k, RC r k t * (d₀ r * (1-t^2))^k.val :=
  sum_congr rfl fun k _ =>
    let h : (d₀ r * rad t)^k.val * (rad t)^k.val =
        (d₀ r * (1-t^2))^k.val := by rw [← mul_pow,mul_assoc,← sq,rad_sq ht]
    let h₀ : (⟨rad t,0⟩:ℂ) = (rad t : ℂ) := rfl
    by rw [scaled,h₀,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,h,mul_zero,mul_zero,add_zero]

def ReTerm (r : Fin 19) (t u v D : ℝ) (k : Fin 13) :=
  RC r k u * (d₀ r ^ k.val * (powers (v-t*u) D k.val).1)

def ImTerm (r : Fin 19) (t u v D : ℝ) (k : Fin 13) :=
  IC r k u * (d₀ r ^ k.val * (powers (v-t*u) D k.val).2)

theorem linear_eq (r : Fin 19) {t : ℝ} (ht : 0 < rad t) (u v z : ℝ) {D : ℝ}
    (hz : z^2 = D) :
    linear r t u (direction t u v (z/rad t)) =
      (∑ k, ReTerm r t u v D k) + (∑ k, ImTerm r t u v D k)*z :=
  let q := direction t u v (z/rad t)
  let e : ((d₀ r * rad t : ℝ):ℂ) * q = (d₀ r:ℂ) * ⟨v-t*u,z⟩ := by
    apply Complex.ext <;> simp only [q,direction,Complex.re_ofReal_mul,Complex.im_ofReal_mul] <;> field_simp
  let e' (n : ℕ) : (((d₀ r * rad t)^n:ℝ):ℂ) * q^n =
      ((d₀ r^n:ℝ):ℂ)*⟨(powers (v-t*u) D n).1,z*(powers (v-t*u) D n).2⟩ := by
    rw [Complex.ofReal_pow,← mul_pow,e,mul_pow,← Complex.ofReal_pow,powers_spec _ _ hz]
  let hr (n : ℕ) : (d₀ r * rad t)^n * (q^n).re = d₀ r^n * (powers (v-t*u) D n).1 := by
    simpa only [Complex.re_ofReal_mul] using congrArg Complex.re (e' n)
  let hi (n : ℕ) : (d₀ r * rad t)^n * (q^n).im = d₀ r^n * (z * (powers (v-t*u) D n).2) := by
    simpa only [Complex.im_ofReal_mul] using congrArg Complex.im (e' n)
  by
    rw [linear, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by
      rw [scaled,hr,hi, ReTerm,ImTerm]
      ring
end
end Thomson18.Marked

