import T18.HeightData

noncomputable section
namespace Thomson18.Height.Cert
open CAP.Interval
set_option exponentiation.threshold 1000

variable {g : Sec}

theorem digits (hg : Good g c277) (p : Pt) (hp : K p) :
    StrictDigits (g.f p)
      1200844674474923186430879863802260987762809341873729040434494099583336579326092259505532346126945306232 100 := by
  have hh := hg.kf p hp rfl
  norm_num [Enc, prc, bias, c277, abs_le, StrictDigits] at hh ⊢
  constructor <;> linarith only [hh]

theorem gradient (hg : Good g c277) : |g.a m| + |g.b m| < R := by
  have ha := hg.ma rfl
  have hb := hg.mb rfl
  norm_num [Enc, prc, bias, c277, abs_le, R] at ha hb ⊢
  rcases abs_choice (g.a m) with e | e <;> rcases abs_choice (g.b m) with d | d <;> linarith only [ha,hb,e,d]

theorem quadratic (hg : Good g c277) (p q : Pt) (hp : J p) (hq : J q) :
    75 ≤ g.l p q ∧ |g.n p q| ≤ 32 ∧ 23 ≤ g.o p q := by
  have hl := hg.l p hp q hq rfl
  have more := And.intro (hg.n p hp q hq rfl) (hg.o p hp q hq rfl)
  norm_num [Enc, prc, bias, c277, abs_le] at hl more ⊢
  refine ⟨by linarith only [hl], ⟨by linarith only [more], by linarith only [more]⟩, by linarith only [more]⟩

theorem diag {l n o : ℝ} (h : 75 ≤ l ∧ |n| ≤ 32 ∧ 23 ≤ o) (x y : ℝ) :
    x^2 + y^2 ≤ l*x^2 + n*x*y + o*y^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr (abs_le.mp h.2.1).2) (sq_nonneg (x-y))
  nlinarith only [hp, mul_nonneg (sub_nonneg.mpr (abs_le.mp h.2.1).1) (sq_nonneg (x+y)),
    mul_nonneg (sub_nonneg.mpr h.1) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr h.2.2) (sq_nonneg y), sq_nonneg x, sq_nonneg y]

theorem lower (hg : Good g c277) {p q : Pt} (hp : J p) (hq : J q) :
    g.a p * (q.1-p.1) + g.b p * (q.2-p.2) +
      ((q.1-p.1)^2 + (q.2-p.2)^2) ≤ g.f q - g.f p := by
  rw [hg.quad p hp q hq]
  linarith only [diag (quadratic hg p q hp hq) (q.1-p.1) (q.2-p.2)]

end Thomson18.Height.Cert

