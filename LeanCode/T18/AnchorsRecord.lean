import T18.AnchorsFrame
/-! # Marked records and their average -/
noncomputable section
namespace Thomson18.Anchors
open Finset
open scoped RealInnerProductSpace

structure Record where
  d : ℕ
  b : ℝ
  h : ℕ → ℝ
  c : ℝ
  ws : ℕ → ℕ → ℝ
  lower : ∀ r : ℝ, 0 < r → r ≤ 2 → minor d b h (1-r^2/2) ≤ r⁻¹
  signs : ∀ n ∈ range d, 0 < h n ∨ (h n = 0 ∧ ∀ k, ws n k = 0)
  opening : -1/2 ≤ c

def Record.scaled (D : Record) (t : ℝ) (n k : ℕ) :=
  if k % 2 = 0 then D.ws n k * (Real.sqrt ((1+t)/2))^(n+1) * (Real.sqrt ((1-t)/2))^k else 0

def Record.score (D : Record) (Y : Configuration) (i j k : Label) :=
  let w := D.scaled ⟪Y i,Y j⟫
  test Y i j D.c (baseCost D.d D.b D.h w)
    (fun k => totalLin D.d w (frame Y i j k)) k

variable {Y : Configuration} {i j : Label}

theorem score_bound (D : Record) (ha : Admissible Y) (hs : Gap.Stationary Y)
    (hij : i ≠ j) (hl : -1 < ⟪Y i,Y j⟫) (hu : ⟪Y i,Y j⟫ < 1) :
    (∑ k ∈ rest i j, D.score Y i j k) ≤ 16 * (energy Y - 120.08446745) :=
  let w := D.scaled ⟪Y i,Y j⟫
  have hsign : ∀ n ∈ range D.d, 0 < D.h n ∨ (D.h n = 0 ∧ ∀ k, w n k = 0) :=
    fun n hn => (D.signs n hn).imp_right fun h =>
      ⟨h.1, fun k => by simp [w, Record.scaled, h.2]⟩
  test_bound (c := D.c) ha hs hij
    (remaining_lower ha hij (frame_unit ha hl hu) (frame_isometry ha hl hu) D.lower w hsign)

theorem no_single (D : Record) (ha : Admissible Y) (hs : Gap.Stationary Y)
    (he : energy Y ≤ 120.08446745) (hij : i ≠ j)
    (hl : -1 < ⟪Y i,Y j⟫) (hu : ⟪Y i,Y j⟫ < 1)
    (hp : ∀ k ∈ rest i j, 0 < D.score Y i j k) : False :=
  have hn : (rest i j).Nonempty := card_pos.mp ((rest_card hij).symm ▸ (by decide : 0 < 16))
  have hb := score_bound D ha hs hij hl hu
  by linarith only [sum_pos hp hn,hb,he]

def score2 (D E : Record) (a b : ℝ) (Y : Configuration) (i j k : Label) :=
  (b - ⟪Y i,Y j⟫) * D.score Y i j k + (⟪Y i,Y j⟫ - a) * E.score Y i j k

theorem no_blend (D E : Record) {a b : ℝ} (ha : Admissible Y) (hs : Gap.Stationary Y)
    (he : energy Y ≤ 120.08446745) (hij : i ≠ j)
    (hl : -1 < a) (hu : b < 1) (ht : a ≤ ⟪Y i,Y j⟫) (ht' : ⟪Y i,Y j⟫ ≤ b)
    (hp : ∀ k ∈ rest i j, 0 < score2 D E a b Y i j k) : False :=
  have hn : (rest i j).Nonempty := card_pos.mp ((rest_card hij).symm ▸ (by decide : 0 < 16))
  have hz : ∀ D : Record, (∑ k ∈ rest i j, D.score Y i j k) ≤ 0 :=
    fun D => (score_bound D ha hs hij (hl.trans_le ht) (ht'.trans_lt hu)).trans (by linarith)
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') (hz D)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (hz E)
  have hm : ∑ k ∈ rest i j, score2 D E a b Y i j k ≤ 0 := by
    simpa only [score2, sum_add_distrib, ← mul_sum] using add_nonpos h₁ h₂
  (sum_pos hp hn).not_ge hm

end Thomson18.Anchors

