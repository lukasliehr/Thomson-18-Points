import T18.AnchorsValue
import T18.AnchorsBand0
import T18.AnchorsBand1
import T18.AnchorsBand2
import T18.AnchorsBand3
import T18.AnchorsOpening

/-! # Four closed Bernstein domains and the Cauchy correction -/
noncomputable section
namespace Thomson18.Anchors
open CAP.Bernstein
open scoped RealInnerProductSpace

theorem sparse_pos {p : Params} {l : List Mon} {tree : Tree}
    (hv : valid p l = true) (h : check p (pack p l) tree = true) (ht : p.th = 1)
    {r s t : ℝ} (r₁ : ((p.c1:ℝ) - p.o1)/p.q1 ≤ r) (r₂ : r ≤ ((p.c1:ℝ) + p.w1 - p.o1)/p.q1)
    (s₁ : ((p.c2:ℝ) - p.o2)/p.q2 ≤ s) (s₂ : s ≤ ((p.c2:ℝ) + p.w2 - p.o2)/p.q2)
    (t₁ : ((p.c3:ℝ) - p.o3)/p.q3 ≤ t) (t₂ : t ≤ ((p.c3:ℝ) + p.w3 - p.o3)/p.q3) :
    0 < value l r s t :=
  ((check_sound p _ tree h r s t r₁ r₂ s₁ s₂ t₁ t₂).2 ht).trans_eq (sparse_eq hv r s t)

def extra (r s t : ℝ) :=
  let d := (s^2 - r^2)/2
  d^10 * (d^2 - 2 + 2*t) / 300

theorem extra_nonpos {X : Configuration} (ha : Admissible X) (i j k : Label) :
    extra ‖X i-X k‖ ‖X j-X k‖ ⟪X i,X j⟫ ≤ 0 :=
  let r := ‖X i-X k‖
  let s := ‖X j-X k‖
  have hd : ⟪X i-X j,X k⟫ = (s^2-r^2)/2 := by
    rw [inner_sub_left, chord ha, chord ha]
    ring
  have he := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (X i-X j) (X k)) 2
  have hs : ((s^2-r^2)/2)^2 - 2 + 2*⟪X i,X j⟫ ≤ 0 := by
    rw [sq_abs, hd, ha.2 k, mul_one, norm_sub_sq_real (X i) (X j), ha.2 i, ha.2 j] at he
    linarith only [he]
  div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Even.pow_nonneg (by decide) _) hs) (by norm_num)

theorem band0 {r s t : ℝ} (hr : 593/1000 ≤ r) (hr' : r ≤ 2)
    (hs : 593/1000 ≤ s) (hs' : s ≤ 2) (ht : 805/1000 ≤ t) (ht' : t ≤ 824/1000) :
    0 < value Band0.terms r s t :=
  sparse_pos Band0.sized Band0.accepted rfl
    (by norm_num [Band0.p]; linarith only [hr]) (by norm_num [Band0.p]; linarith only [hr'])
    (by norm_num [Band0.p]; linarith only [hs]) (by norm_num [Band0.p]; linarith only [hs'])
    (by norm_num [Band0.p]; linarith only [ht]) (by norm_num [Band0.p]; linarith only [ht'])

theorem band1 {r s t : ℝ} (hr : 78/125 ≤ r) (hr' : r ≤ 2)
    (hs : 78/125 ≤ s) (hs' : s ≤ 2) (ht : 780/1000 ≤ t) (ht' : t ≤ 805/1000) :
    0 < value Band1.terms r s t :=
  sparse_pos Band1.sized Band1.accepted rfl
    (by norm_num [Band1.p]; linarith only [hr]) (by norm_num [Band1.p]; linarith only [hr'])
    (by norm_num [Band1.p]; linarith only [hs]) (by norm_num [Band1.p]; linarith only [hs'])
    (by norm_num [Band1.p]; linarith only [ht]) (by norm_num [Band1.p]; linarith only [ht'])

theorem band2 {r s t : ℝ} (hr : 663/1000 ≤ r) (hr' : r ≤ 2)
    (hs : 663/1000 ≤ s) (hs' : s ≤ 2) (ht : 760/1000 ≤ t) (ht' : t ≤ 780/1000) :
    0 < value Band2.terms r s t :=
  sparse_pos Band2.sized Band2.accepted rfl
    (by norm_num [Band2.p]; linarith only [hr]) (by norm_num [Band2.p]; linarith only [hr'])
    (by norm_num [Band2.p]; linarith only [hs]) (by norm_num [Band2.p]; linarith only [hs'])
    (by norm_num [Band2.p]; linarith only [ht]) (by norm_num [Band2.p]; linarith only [ht'])

theorem band3 {r s t : ℝ} (hr : 9/13 ≤ r) (hr' : r ≤ 2)
    (hs : 9/13 ≤ s) (hs' : s ≤ 2) (ht : 744/1000 ≤ t) (ht' : t ≤ 760/1000) :
    0 < value Band3.terms r s t :=
  sparse_pos Band3.sized Band3.accepted rfl
    (by norm_num [Band3.p]; linarith only [hr]) (by norm_num [Band3.p]; linarith only [hr'])
    (by norm_num [Band3.p]; linarith only [hs]) (by norm_num [Band3.p]; linarith only [hs'])
    (by norm_num [Band3.p]; linarith only [ht]) (by norm_num [Band3.p]; linarith only [ht'])

theorem final_sign {X : Configuration} (ha : Admissible X) (i j k : Label)
    (h1 : ⟪X i,X k⟫ ≤ 760 / 1000) (h2 : ⟪X j,X k⟫ ≤ 760 / 1000)
    (hl : 744 / 1000 ≤ ⟪X i,X j⟫) (hu : ⟪X i,X j⟫ ≤ 760 / 1000) :
    0 < value Band3.terms ‖X i-X k‖ ‖X j-X k‖ ⟪X i,X j⟫ / 2^80 -
      extra ‖X i-X k‖ ‖X j-X k‖ ⟪X i,X j⟫ :=
  have h₁ : (9:ℝ) / 13 ≤ ‖X i-X k‖ := by
    nlinarith only [h1,chord ha i k,norm_nonneg (X i-X k)]
  have h₂ : (9:ℝ) / 13 ≤ ‖X j-X k‖ := by
    nlinarith only [h2,chord ha j k,norm_nonneg (X j-X k)]
  have hp := band3 h₁ (chord_upper ha i k) h₂ (chord_upper ha j k) hl hu
  sub_pos.mpr ((extra_nonpos ha i j k).trans_lt (div_pos hp (by positivity)))

#print axioms final_sign
end Thomson18.Anchors

