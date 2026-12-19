import T18.MarkedCellMixed

/-! # The eight records with no common neighbor have no imaginary term

For each active order the Chebyshev columns of the final imaginary row
vanish. At order zero there is no such row. This is checked on the actual
packed slots, without inspecting the proposed Cholesky factor. -/
namespace Thomson18.Marked.Cell
noncomputable section

def allN (f : Nat → Bool) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => b && f i)

def imaginaryFree (D : Endpoint) : Bool :=
  decide (D.normal = 0) &&
    allN (fun k => allN (fun j =>
      if Nat.blt (13-k+1) (params k).n then Nat.beq (digit D k j (13-k+1)) 1125899906842624
      else true) (13-k)) 13

theorem no_imaginary : ∀ r : Fin 19,
    (endpoint r).common = 0 → imaginaryFree (endpoint r) = true := by
  decide +kernel

theorem allN_sound (f : Nat → Bool) (n : Nat) (ok : allN f n = true) (i : Nat) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    let ⟨h,g⟩ := Bool.and_eq_true_iff.mp (show (allN f n && f n) = true from ok)
    exact (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim (fun eq => eq.symm ▸ g) (ih h)

variable {r : Fin 19} (hr : (endpoint r).common = 0)
include hr

theorem zero_imaginary_slot (b : Fin 13) (i j : Ix b)
    (hi : i.val = 13-b.val+1) (hj : j.val < 13-b.val) : block r b i j = 0 :=
  let D := endpoint r
  have ho := (Bool.and_eq_true_iff.mp (no_imaginary r hr)).2
  have hk := allN_sound _ 13 ho b b.isLt
  have hs := allN_sound _ _ hk j hj
  have hm : digit D b j i = 1125899906842624 := by
    simpa only [← hi, Nat.blt_eq, if_pos i.isLt, Nat.beq_eq] using hs
  have hd : CAP.PSD.dataEntry (params b) (raw D b).1 j i = 0 :=
    calc
      _ = (digit D b j i:ℤ) - 2^50 :=
        (congrArg (fun v : ℕ => (v:ℤ)-2^50) (digit_eq D b j i)).symm
      _ = 0 := by rw [hm]; norm_num
  have hlt : j < i := Fin.lt_def.mpr (by omega)
  have hh : CAP.PSD.gram (params b) (raw D b).1 i j = 0 := by
    rw [CAP.PSD.gram, if_neg hlt.ne', if_neg hlt.not_gt, hd]
  have hE : block r b i j =
      (CAP.PSD.gram (params b) (raw D b).1 i j:ℝ) / 2^53 := by
    simp [D, block, Matrix.smul_apply,div_eq_mul_inv,mul_comm]
  by rw [hE,hh]; norm_num

theorem zero_ic (b : Fin 13) (u : ℝ) : IC r b u = 0 :=
  have step (i j : Ix b) : islot b i * (block r b i j * basis b u j) = 0 :=
    if hi : i.val = 13-b.val+1 then
      if hj : j.val < 13-b.val then by simp only [zero_imaginary_slot hr _ i j hi hj,
        zero_mul, mul_zero]
      else by simp [basis,hj]
    else by
      by_cases he : i.val = 13 - b.val <;> simp [islot,extra,he,hi]
  show (∑ i : Ix b, ∑ j : Ix b, islot b i * (block r b i j * basis b u j)) = 0 from
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => step i j

theorem zero_q (x y z : ℝ) : Poly.Q r x y z = 0 :=
  have hn : (endpoint r).normal = 0 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (no_imaginary r hr)).1
  by simp [Poly.Q, hn, ImTerm, zero_ic hr]

omit hr in
theorem zero_right {i j : Fin 19} (h : Adjacent 0 i j) (x y z σ : ℝ) :
    Poly.right i j x y z σ = 0 := by
  simp [Poly.right,blend,zero_q h.left, zero_q h.right]

#print axioms no_imaginary
#print axioms zero_right
end
end Thomson18.Marked.Cell

