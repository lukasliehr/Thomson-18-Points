import T18.MatrixArithmetic
import T18.GapDefs
/-! # Coordinate boxes for the 90-digit intervals -/
namespace Thomson18.LocalMatrix
open CAP.Interval
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem cell (n : ℕ) (x : ℝ)
    (h : |x * 2^48 - ((n:ℝ) - 4611686018427387904)| ≤ 1) :
    E (n, 1, true) x :=
  FEnc.of_enc (by simpa only [Enc, bias, Nat.cast_one, Nat.cast_ofNat] using h)

theorem coordinates_sound {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) :
    ∀ i : Label, ∀ k : Fin 3, E (xyz i k) (rings a b i k) := by
  norm_num [StrictDigits] at ha hb
  exact
   have h₁ : 675147168450299624 / 10^18 ≤ a := by
    linarith only [ha.1]
   have h₂ : a ≤ 675147168450299625 / 10^18 := by
    linarith only [ha.2]
   have h₃ : 203410424343164995 / 10^18 ≤ b := by
    linarith only [hb.1]
   have h₄ : b ≤ 203410424343164996 / 10^18 := by
    linarith only [hb.2]
   have aₗ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 675147168450299624 / 10^18) h₁ 2
   have aᵤ := pow_le_pow_left₀ (le_trans (by norm_num) h₁) h₂ 2
   have bₗ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 203410424343164995 / 10^18) h₃ 2
   have bᵤ := pow_le_pow_left₀ (le_trans (by norm_num) h₃) h₄ 2
   have posO := cell 4611686018427387904 (0)
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [], by simp only [Nat.cast_ofNat]; linarith only []⟩)
   have posN := cell 4611967493404098560 (1)
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [], by simp only [Nat.cast_ofNat]; linarith only []⟩)
   have negN := cell 4611404543450677248 (-(1))
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [], by simp only [Nat.cast_ofNat]; linarith only []⟩)
   have posa := cell 4611876055460903717 (a)
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [h₁, h₂], by simp only [Nat.cast_ofNat]; linarith only [h₁, h₂]⟩)
   have nega := cell 4611495981393872091 (-(a))
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [h₁, h₂], by simp only [Nat.cast_ofNat]; linarith only [h₁, h₂]⟩)
   have posb := cell 4611743273371842601 (b)
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [h₃, h₄], by simp only [Nat.cast_ofNat]; linarith only [h₃, h₄]⟩)
   have negb := cell 4611628763482933207 (-(b))
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [h₃, h₄], by simp only [Nat.cast_ofNat]; linarith only [h₃, h₄]⟩)
   have uₗ : 207639322881706 / 2^48 ≤ Real.sqrt (1 - a^2) :=
    Real.le_sqrt_of_sq_le (by linarith only [aᵤ])
   have uᵤ : Real.sqrt (1 - a^2) ≤ 207639322881708 / 2^48 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [aₗ]⟩
   have posu := cell 4611893657750269611 (Real.sqrt (1 - a^2))
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [uₗ, uᵤ], by simp only [Nat.cast_ofNat]; linarith only [uₗ, uᵤ]⟩)
   have negu := cell 4611478379104506197 (-(Real.sqrt (1 - a^2)))
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [uₗ, uᵤ], by simp only [Nat.cast_ofNat]; linarith only [uₗ, uᵤ]⟩)
   have vₗ : 194871796124725 / 2^48 ≤ Real.sqrt ((1 - b^2) / 2) :=
    Real.le_sqrt_of_sq_le (by linarith only [bᵤ])
   have vᵤ : Real.sqrt ((1 - b^2) / 2) ≤ 194871796124727 / 2^48 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [bₗ]⟩
   have posv := cell 4611880890223512630 (Real.sqrt ((1 - b^2) / 2))
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [vₗ, vᵤ], by simp only [Nat.cast_ofNat]; linarith only [vₗ, vᵤ]⟩)
   have negv := cell 4611491146631263178 (-(Real.sqrt ((1 - b^2) / 2)))
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [vₗ, vᵤ], by simp only [Nat.cast_ofNat]; linarith only [vₗ, vᵤ]⟩)
   have wₗ : 275590337003592 / 2^48 ≤ Real.sqrt (1 - b^2) :=
    Real.le_sqrt_of_sq_le (by linarith only [bᵤ])
   have wᵤ : Real.sqrt (1 - b^2) ≤ 275590337003594 / 2^48 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [bₗ]⟩
   have posw := cell 4611961608764391497 (Real.sqrt (1 - b^2))
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [wₗ, wᵤ], by simp only [Nat.cast_ofNat]; linarith only [wₗ, wᵤ]⟩)
   have negw := cell 4611410428090384311 (-(Real.sqrt (1 - b^2)))
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [wₗ, wᵤ], by simp only [Nat.cast_ofNat]; linarith only [wₗ, wᵤ]⟩)
   have zₗ : 146823173250637 / 2^48 ≤ Real.sqrt ((1 - a^2) / 2) :=
    Real.le_sqrt_of_sq_le (by linarith only [aᵤ])
   have zᵤ : Real.sqrt ((1 - a^2) / 2) ≤ 146823173250639 / 2^48 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [aₗ]⟩
   have posz := cell 4611832841600638542 (Real.sqrt ((1 - a^2) / 2))
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [zₗ, zᵤ], by simp only [Nat.cast_ofNat]; linarith only [zₗ, zᵤ]⟩)
   have negz := cell 4611539195254137266 (-(Real.sqrt ((1 - a^2) / 2)))
    (abs_le.mpr ⟨by simp only [Nat.cast_ofNat]; linarith only [zₗ, zᵤ], by simp only [Nat.cast_ofNat]; linarith only [zₗ, zᵤ]⟩)
   fun i k => by
    fin_cases i <;> fin_cases k
    · exact posO
    · exact posO
    · exact posN
    · exact posO
    · exact posO
    · exact negN
    · exact posu
    · exact posO
    · exact posa
    · exact posO
    · exact posu
    · exact posa
    · exact negu
    · exact posO
    · exact posa
    · exact posO
    · exact negu
    · exact posa
    · exact posv
    · exact posv
    · exact posb
    · exact negv
    · exact posv
    · exact posb
    · exact negv
    · exact negv
    · exact posb
    · exact posv
    · exact negv
    · exact posb
    · exact posw
    · exact posO
    · exact negb
    · exact posO
    · exact posw
    · exact negb
    · exact negw
    · exact posO
    · exact negb
    · exact posO
    · exact negw
    · exact negb
    · exact posz
    · exact posz
    · exact nega
    · exact negz
    · exact posz
    · exact nega
    · exact negz
    · exact negz
    · exact nega
    · exact posz
    · exact negz
    · exact nega

end
end Thomson18.LocalMatrix

