import T18.MatrixPositive
import T18.MatrixInteger

/-! # Enclosure and quantitative 54-row margin for the integer Gram factor -/
namespace Thomson18.LocalMatrix
open Matrix Finset
noncomputable section

def F : Matrix (Fin 54) (Fin 54) ℝ := fun i k => (Aint i k : ℝ) / 2^24
def residual (X : Configuration) : Matrix (Fin 54) (Fin 54) ℝ :=
  H X - (1 / 50 : ℝ) • 1 - F * Fᵀ

theorem gram_compare (i j : Fin 54) :
    |(F * Fᵀ) i j - (Pint i j : ℝ) / 2^23| ≤ 12 / 2^23 :=
  have h₀ : |(∑ k, (Aint i k:ℝ) * Aint j k) - (2:ℝ)^25 * Pint i j| ≤ 3*2^27 := by
    exact_mod_cast comparison i j
  have h₁ : (F * Fᵀ) i j = (∑ k, (Aint i k:ℝ) * Aint j k) / 2^48 :=
    calc
      _ = ∑ k, (Aint i k:ℝ) * Aint j k / 2^48 :=
        Finset.sum_congr rfl (fun k _ => show (Aint i k:ℝ)/2^24 * ((Aint j k:ℝ)/2^24) = _
          from by ring)
      _ = _ := (Finset.sum_div _ _ _).symm
  abs_le.mpr ⟨by linarith only [(abs_le.mp h₀).1, h₁],
              by linarith only [(abs_le.mp h₀).2, h₁]⟩

variable {X : Configuration}
theorem tight_deviation (h : Inside X) (i j : Fin 54) :
    |(H X i j - if i = j then 2092 / 100000 else 0) - G i j / 2^24| ≤ 3 / 2^25 :=
  let ok := (Bool.and_eq_true_iff.mp (all_sound tight_check i j)).1
  have hh := eContain (eValue h i j) ok rfl
  have h₀ : |(H X i j - if i = j then 2092 / 100000 else 0) * 2^48 -
      (((target i j).1:ℝ) - bias)| ≤ (↑(25165824:ℕ):ℝ) := hh
  have h₁ : |(H X i j - if i = j then 2092 / 100000 else 0) * 2^48 -
      G i j * 2^24| ≤ 25165824 := by simpa only [target_G, Nat.cast_ofNat] using h₀
  abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1], by linarith only [(abs_le.mp h₁).2]⟩

theorem enclosure (h : Inside X) (i j : Fin 54) :
    |H X i j - (if i = j then 1 / 50 + 1 / 1000 else 0) - (Pint i j:ℝ) / 2^23| ≤ 1 / 2^23 :=
  if he : i = j then
    have hg : G i j = 2 * ((Pint i j:ℝ) + 671) :=
      show ((CAP.PSD.gram params rows i j:ℤ):ℝ) = _ from
        by exact_mod_cast (show CAP.PSD.gram params rows i j = 2 * (Pint i j + 671)
          from by simpa only [he] using P_diag j)
    have hu : |H X i j - 2092/100000 - G i j/2^24| ≤ 3/2^25 := by
      simpa only [if_pos he] using tight_deviation h i j
    have hd : |H X i j - (1 / 50 + 1 / 1000) - (Pint i j:ℝ) / 2^23| ≤ 1 / 2^23 :=
      abs_le.mpr ⟨by linarith only [hg, (abs_le.mp hu).1],
                  by linarith only [hg, (abs_le.mp hu).2]⟩
    by simpa only [if_pos he] using hd
  else
    have hg : G i j = 2 * (Pint i j:ℝ) :=
      show ((CAP.PSD.gram params rows i j:ℤ):ℝ) = _ from by exact_mod_cast P_off i j he
    have hu : |H X i j - 0 - G i j/2^24| ≤ 3/2^25 := by
      simpa only [if_neg he] using tight_deviation h i j
    have hd : |H X i j - 0 - (Pint i j:ℝ) / 2^23| ≤ 1 / 2^23 :=
      abs_le.mpr ⟨by linarith only [hg, (abs_le.mp hu).1],
                  by linarith only [hg, (abs_le.mp hu).2]⟩
    by simpa only [if_neg he] using hd


theorem residual_bound (h : Inside X) (i j : Fin 54) :
    |residual X i j - if i = j then 1 / 1000 else 0| ≤ 13 / 2^23 :=
  have hA := abs_le.mp (enclosure h i j)
  have hB := abs_le.mp (gram_compare i j)
  have he : residual X i j =
      H X i j - (if i = j then 1 / 50 else 0) - (F * Fᵀ) i j := by
    simp [residual, Matrix.one_apply]
  by
    rw [he]
    by_cases e : i = j <;> simp only [e, if_true, if_false] at hA hB ⊢ <;>
      exact abs_le.mpr ⟨by linarith only [hA.1, hB.2], by linarith only [hA.2, hB.1]⟩

/-- C16, with the same two-sided error constants and residual margin as the paper. -/
theorem margin {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90)
    (had : Admissible (rings a b)) (i : Fin 54) :
    (∑ j, if j = i then 0 else |residual (rings a b) i j|) + 9 / 10000 <
      residual (rings a b) i i :=
  let h := inside ha hb had
  have hu : ∀ j : Fin 54, (if j = i then 0 else |residual (rings a b) i j|) ≤ 13/2^23 :=
    fun j =>
      if hji : j = i then by norm_num [hji]
      else by simpa only [if_neg hji, if_neg (Ne.symm hji), sub_zero] using residual_bound h i j
  have hs : (∑ j, if j = i then 0 else |residual (rings a b) i j|) ≤ (54:ℝ) * (13/2^23) :=
    calc
      _ ≤ ∑ _j : Fin 54, (13:ℝ)/2^23 := Finset.sum_le_sum (fun j _ => hu j)
      _ = _ := by simp
  have hd : -(13/2^23:ℝ) ≤ residual (rings a b) i i - 1/1000 := by
    simpa only [ite_true, eq_self] using (abs_le.mp (residual_bound h i i)).1
  by linarith only [hs, hd]

#print axioms margin
end
end Thomson18.LocalMatrix

