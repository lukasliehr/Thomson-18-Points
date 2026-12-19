import T18.AnchorsPass
import T18.AnchorsTaylor
import T18.AnchorsCapRecords
import T18.Marked

/-! # The cap chain, parameterized by the four remaining polynomial comparisons -/
noncomputable section
namespace Thomson18.Anchors
open scoped RealInnerProductSpace

def num0 : ℝ := 160128153805087 / 10^14
def num1 : ℝ := 150755672288881 / 10^14
def num2 : ℝ := 144337567297406 / 10^14
def num3 : ℝ := 139754248593736 / 10^14

def Matches (R : Record) (d a : ℝ) (terms : List Mon) : Prop :=
  ∃ scale : ℝ, 0 < scale ∧ ∀ r s t : ℝ, value terms r s t = scale * R.raw d a r s t

structure Conversion : Prop where
  first : Matches cap0.cert (805/1000) num0 Band0.terms
  second : Matches cap1.cert (780/1000) num1 Band1.terms
  third : Matches cap2.cert (760/1000) num2 Band2.terms
  fourth : ∀ r s t : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ t →
    value Band3.terms r s t / 2^80 - extra r s t ≤
      blend cap3.cert cap4.cert (744/1000) (760/1000) num3 r s t

def CapAt (X : Configuration) (e : ℝ) := ∀ i j, i ≠ j → ⟪X i,X j⟫ ≤ e

variable {X : Configuration} {i j k : Label}

theorem mem_rest (hk : k ∈ rest i j) : i ≠ k ∧ j ≠ k :=
  ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm,
    (Finset.mem_erase.mp hk).1.symm⟩

theorem lower_chord (ha : Admissible X) {r e : ℝ} (hc : CapAt X e)
    (hr : r^2 ≤ 2 - 2*e) (hij : i ≠ j) : r ≤ ‖X i-X j‖ := by
  nlinarith only [norm_nonneg (X i-X j),hr,hc i j hij,chord ha i j]

theorem raw_positive (R : Record) {d a : ℝ}
    (hy : Admissible X) (hij : i ≠ j) (hk : k ∈ rest i j)
    (hd : -1 < d) (hl : d ≤ ⟪X i,X j⟫) (hu : ⟪X i,X j⟫ < 1)
    (ha : a^2 * (2-2*d) ≤ 1)
    (h : 0 < R.raw d a ‖X i-X k‖ ‖X j-X k‖ ⟪X i,X j⟫) :
    0 < R.score X i j k :=
  let ⟨hi,hj⟩ := mem_rest hk
  pos_of_mul_pos_right (h.trans_le (raw_bound R hy hij hi hj hd hl hu ha))
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))

theorem advance (hy : Admissible X) (hs : Gap.Stationary X) (he : energy X ≤ 120.08446745)
    {d e a lower : ℝ} {R : Record} {terms : List Mon} (cv : Matches R d a terms)
    (sign : ∀ {r s t : ℝ}, lower ≤ r → r ≤ 2 → lower ≤ s → s ≤ 2 →
      d ≤ t → t ≤ e → 0 < value terms r s t)
    (hd : -1 < d) (hu : e < 1) (ha : a^2 * (2-2*d) ≤ 1)
    (hb : lower^2 ≤ 2-2*e) (hc : CapAt X e) : CapAt X d :=
  let ⟨_scale,hscale,hcv⟩ := cv
  fun i j hij => le_of_not_gt fun hl =>
    have ht := hc i j hij
    no_single R hy hs he hij (hd.trans hl) (ht.trans_lt hu) (fun k hk =>
      let ⟨hi,hj⟩ := mem_rest hk
      have sig := sign (lower_chord hy hc hb hi) (chord_upper hy i k)
        (lower_chord hy hc hb hj) (chord_upper hy j k) hl.le ht
      raw_positive R hy hij hk hd hl.le (ht.trans_lt hu) ha
        (pos_of_mul_pos_right (sig.trans_eq (hcv _ _ _)) hscale.le))

theorem blend_positive (D E : Record) {d e a : ℝ}
    (hy : Admissible X) (hij : i ≠ j) (hk : k ∈ rest i j)
    (hd : -1 < d) (hl : d ≤ ⟪X i,X j⟫) (hu : ⟪X i,X j⟫ ≤ e) (he : e < 1)
    (ha : a^2 * (2-2*d) ≤ 1)
    (h : 0 < blend D E d e a ‖X i-X k‖ ‖X j-X k‖ ⟪X i,X j⟫) :
    0 < score2 D E d e X i j k :=
  let ⟨hi,hj⟩ := mem_rest hk
  have hp := mul_le_mul_of_nonneg_left
    (raw_bound D hy hij hi hj hd hl (hu.trans_lt he) ha) (sub_nonneg.mpr hu)
  have hq := mul_le_mul_of_nonneg_left
    (raw_bound E hy hij hi hj hd hl (hu.trans_lt he) ha) (sub_nonneg.mpr hl)
  have hb : 0 < ‖X i-X k‖^3 * ‖X j-X k‖^3 * score2 D E d e X i j k :=
    (h.trans_le (add_le_add hp hq)).trans_eq (by unfold score2; ring)
  pos_of_mul_pos_right hb (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))

theorem cap (cv : Conversion) (hy : Admissible X) (hs : Gap.Stationary X)
    (he : energy X ≤ 120.08446745) : Marked.Cap X :=
  have c0 : CapAt X (824/1000) := fun _ _ h => (initial_cap hy he h).le.trans (by norm_num)
  have c1 := advance hy hs he cv.first (@band0) (by norm_num) (by norm_num)
    (by norm_num [num0]) (by norm_num) c0
  have c2 := advance hy hs he cv.second (@band1) (by norm_num) (by norm_num)
    (by norm_num [num1]) (by norm_num) c1
  have c3 := advance hy hs he cv.third (@band2) (by norm_num) (by norm_num)
    (by norm_num [num2]) (by norm_num) c2
  fun i j hij => le_of_not_gt fun hl =>
    let hu := c3 i j hij
    no_blend cap3.cert cap4.cert hy hs he hij (by norm_num) (by norm_num) hl.le hu
      (fun k hk =>
        let ⟨hi,hj⟩ := mem_rest hk
        have hp := final_sign hy i j k (c3 i k hi) (c3 j k hj) hl.le hu
        blend_positive _ _ hy hij hk (by norm_num) hl.le hu (by norm_num)
          (by norm_num [num3]) (hp.trans_le (cv.fourth _ _ _ (norm_nonneg _) (norm_nonneg _)
            (by linarith only [hl]))))

#print axioms cap
end Thomson18.Anchors

