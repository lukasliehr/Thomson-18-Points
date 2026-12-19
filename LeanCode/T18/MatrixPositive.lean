import T18.MatrixBlock

/-! # Strict positivity of the real local quadratic form -/
namespace Thomson18.LocalMatrix
open scoped RealInnerProductSpace
open Matrix Finset
noncomputable section

theorem entry_symm (X : Configuration) (i : Label) (k : Fin 3) (j : Label) (l : Fin 3) :
    entry X i k j l = entry X j l i k :=
  have hrot : rotation X i k j l = rotation X j l i k := by
    simp only [rotation, show l = k ↔ k = l from eq_comm, real_inner_comm (X j) (X i),
      mul_comm (X j k) (X i l)]
  have hint : interaction X i k j l = interaction X j l i k :=
    if he : i = j then by
      simp [interaction, radialPair, he, show l = k ↔ k = l from eq_comm, mul_left_comm, mul_assoc, mul_comm]
    else by
      simp only [interaction, if_neg he, if_neg (Ne.symm he), beta, half,
        norm_sub_rev (X j) (X i), real_inner_comm (X j) (X i),
        show l = k ↔ k = l from eq_comm, mul_right_comm _ (X j k) (X i l)]
  congrArg₂ (· + ·) hrot hint

theorem H_symm (X : Configuration) (r c : Fin 54) : H X r c = H X c r :=
  entry_symm X (unstack r).1 (unstack r).2 (unstack c).1 (unstack c).2

theorem G_symm (r c : Fin 54) : G r c = G c r :=
  congrArg (Int.cast : ℤ → ℝ) (CAP.PSD.gram_symm params rows r c)

/-- Error matrix after removing the dyadic, kernel-checked positive form. -/
def R (X : Configuration) : Matrix (Fin 54) (Fin 54) ℝ :=
  H X - (1 / 50 : ℝ) • 1 - (1 / 2^24 : ℝ) • G

theorem R_entry (X : Configuration) (i j : Fin 54) :
    R X i j = H X i j - (if i = j then 1 / 50 else 0) - G i j / 2^24 := by
  simp [R, Matrix.one_apply, div_eq_mul_inv, mul_comm]

theorem R_symm (X : Configuration) (i j : Fin 54) : R X i j = R X j i := by
  simp only [R_entry, H_symm X i j, G_symm i j, show i = j ↔ j = i from eq_comm]

variable {X : Configuration}
theorem R_margin (h : Inside X) (i : Fin 54) :
    (∑ j, if j = i then 0 else |R X i j|) + 9 / 10000 < R X i i :=
  have hu : ∀ j : Fin 54, (if j = i then 0 else |R X i j|) ≤ 1/2^23 :=
    fun j =>
      if hji : j = i then by norm_num [hji]
      else by simpa only [if_neg hji, R_entry, if_neg (Ne.symm hji)] using deviation h i j
  have hs : (∑ j, if j = i then 0 else |R X i j|) ≤ (54:ℝ) * (1/2^23) :=
    calc
      _ ≤ ∑ _j : Fin 54, (1:ℝ)/2^23 := Finset.sum_le_sum (fun j _ => hu j)
      _ = _ := by simp
  have hd : -(1/2^23:ℝ) ≤ H X i i - 2092 / 100000 - G i i / 2^24 := by
    simpa only [ite_true, eq_self] using (abs_le.mp (deviation h i i)).1
  have he : R X i i = H X i i - 1 / 50 - G i i / 2^24 := by
    simpa only [ite_true, eq_self] using R_entry X i i
  by linarith only [hs, hd, he]

theorem R_pos (h : Inside X) : (R X).PosDef :=
  CAP.PSD.posDef_of_dominant (R X) (R_symm X) (fun i => by linarith only [R_margin h i])

/-- The comparison is uniform on both printed height intervals. -/
theorem matrix_pos {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90)
    (had : Admissible (rings a b)) :
    (H (rings a b) - (1 / 50 : ℝ) • (1 : Matrix (Fin 54) (Fin 54) ℝ)).PosDef :=
  let h := inside ha hb had
  have hp := (R_pos h).add (G_pos.smul (by positivity : (0:ℝ) < 1 / 2^24))
  show (H (rings a b) - (1 / 50 : ℝ) • (1 : Matrix (Fin 54) (Fin 54) ℝ)).PosDef from
    by simpa only [R, sub_add_cancel] using hp

#print axioms matrix_pos
end
end Thomson18.LocalMatrix

