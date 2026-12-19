import T18.MatrixArithmetic

/-! # Identification of the packed target with the Lean4CAP matrix -/
namespace Thomson18.LocalMatrix
open CAP CAP.PSD
noncomputable section

theorem offset_eq (r : Nat) : offset r = triOff 54 r := by
  induction r with
  | zero => exact (triOff_zero _).symm
  | succ r ih => exact (congrArg (· + (54 - r)) ih).trans (triOff_succ _ _).symm

theorem packedEntry_eq (r c : Nat) : packedEntry r c = triEnt 72 54 rows r (c-r) :=
  congrArg (fun n => slot 72 rows (n + (c-r))) (offset_eq r)

theorem data_cast (r c : Nat) :
    (dataEntry params rows r c : ℝ) = (packedEntry r c : ℝ) - 34359738368 :=
  calc
    _ = (((triEnt 72 54 rows r (c-r) : ℤ) - 2 ^ 35 : ℤ) : ℝ) := rfl
    _ = _ := by norm_num [packedEntry_eq]

theorem raw_eq (r c : Fin 54) :
    (raw r c : ℝ) - 34359738368 =
      if c < r then (dataEntry params rows c r : ℝ) else (dataEntry params rows r c : ℝ) := by
  simp only [raw, Nat.blt_eq, ← Fin.lt_def, data_cast, apply_ite Nat.cast, ite_sub]

theorem target_cast (r c : Fin 54) :
    ((target r c).1:ℝ) - bias =
      ((raw r c:ℝ) - 34359738368) * (factorScale r c:ℝ) :=
  have hs : 34359738368 * factorScale r c ≤ bias := by
    unfold factorScale; split <;> decide
  calc
    _ = (((bias - 34359738368 * factorScale r c + raw r c * factorScale r c : ℕ) : ℝ) - ↑bias) := rfl
    _ = _ := by
      rw [Nat.cast_add, Nat.cast_sub hs, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring

theorem target_G (r c : Fin 54) :
    ((target r c).1:ℝ) - bias = G r c * 2^24 := by
  have Gentry : G r c = ((if r = c then 2 * dataEntry params rows r r
    else if r < c then dataEntry params rows r c else dataEntry params rows c r : ℤ) : ℝ) := rfl
  rw [Gentry, target_cast, raw_eq]
  rcases lt_trichotomy r c with lt | eq | gt
  · norm_num [lt, lt.ne, lt.not_gt, factorScale, Nat.beq_eq, ← Fin.ext_iff]
  · subst c
    norm_num [factorScale, Nat.beq_eq]
    ring
  · norm_num [gt, gt.ne', gt.not_gt, factorScale, Nat.beq_eq, ← Fin.ext_iff]

end
end Thomson18.LocalMatrix

