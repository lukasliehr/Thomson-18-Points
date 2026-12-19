import CAP.Interval.Ball
import T18.MatrixKernel

/-! # Soundness of the operations and the two-dimensional test -/
namespace Thomson18.LocalMatrix
open CAP CAP.Interval
noncomputable section

abbrev E := FEnc 48 bias

variable {x y : Ball} {u v : ℝ}

theorem eK (n : ℕ) : E (K n) n :=
  FEnc.of_enc (by simpa [Nat.shiftLeft_eq] using nat_sound 48 bias n)

theorem e0 : E (K 0) 0 := by simpa using eK 0
theorem e1 : E (K 1) 1 := by simpa using eK 1
theorem e2 : E (K 2) 2 := by simpa using eK 2
theorem e80 : E (K 80) 80 := by simpa using eK 80
theorem e240 : E (K 240) 240 := by simpa using eK 240
theorem e480 : E (K 480) 480 := by simpa using eK 480
theorem ePlus (h : E x u) (k : E y v) : E (plus x y) (u+v) := fadd_sound h k
theorem eMinus (h : E x u) (k : E y v) : E (minus x y) (u-v) := fsub_sound h k
theorem eTimes (h : E x u) (k : E y v) : E (times x y) (u*v) := fmul_sound h k
theorem eRecip (h : E x u) : E (recip x) u⁻¹ := finv_sound h
theorem eOver (h : E x u) (k : E y v) : E (over x y) (u/v) :=
  (div_eq_mul_inv u v).symm ▸ eTimes h (eRecip k)
theorem eSquare (h : E x u) : E (square x) (u^2) := (sq u).symm ▸ eTimes h h
theorem eCube (h : E x u) : E (cube x) (u^3) := (pow_succ u 2).symm ▸ eTimes (eSquare h) h
theorem eSqrt (t : ℕ) (h : E x u) : E (fsqrt 48 bias x t) (Real.sqrt u) := fsqrt_sound h

theorem eShift : E shift (2092 / 100000) := by simpa [shift] using eOver (eK 2092) (eK 100000)

theorem eAbsAux {p b : ℕ} (h : FEnc p b x u) :
    FEnc p b (Nat.add b (Nat.add (Nat.sub x.1 b) (Nat.sub b x.1)), x.2) |u| := fun hf =>
  have p0 := (abs_abs_sub_abs_le (u * 2^p) ((x.1:ℝ) - b)).trans (h hf)
  have H : ((b + ((x.1 - b) + (b - x.1)) : ℕ):ℝ) - b = |(x.1:ℝ) - b| := by
    rw [Nat.cast_add, add_sub_cancel_left, Nat.cast_add, abs_cast_sub]
  show abs (|u| * 2^p - (((b + ((x.1 - b) + (b - x.1)) : ℕ):ℝ) - (b:ℝ))) ≤ ↑x.2.1 from
    by simpa only [H, abs_mul, abs_of_pos (two_pow_pos' p)] using p0

theorem eMag (h : E x u) : E (magnitude x) |u| := eAbsAux h

theorem eContain (h : E x u) (c : contain x y = true) : E y u := fun _ =>
  let ⟨hc, h₂⟩ := Bool.and_eq_true_iff.mp c
  let ⟨hf, h₁⟩ := Bool.and_eq_true_iff.mp hc
  have hup : x.1 + x.2.1 ≤ y.1 + y.2.1 := Nat.le_of_ble_eq_true h₁
  have hlo : y.1 + x.2.1 ≤ x.1 + y.2.1 := Nat.le_of_ble_eq_true h₂
  have h₃ : (x.1:ℝ) + x.2.1 ≤ (y.1:ℝ) + y.2.1 := by exact_mod_cast hup
  have h₄ : (y.1:ℝ) + x.2.1 ≤ (x.1:ℝ) + y.2.1 := by exact_mod_cast hlo
  have hh := abs_le.mp (h hf)
  abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem every_sound (f : Nat → Bool) (n : Nat) (ok : every f n = true) (i : Nat) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    let ⟨h,g⟩ := Bool.and_eq_true_iff.mp (show (every f n && f n) = true from ok)
    exact (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim (fun eq => eq.symm ▸ g) (ih h)

theorem all_sound {f : Nat → Nat → Bool} {n : Nat} (ok : grid f n = true) (i j : Fin n) :
    f i j = true := every_sound (f i) n (every_sound _ _ ok i i.2) j j.2

theorem bs_sound (f : ℕ → Ball) (g : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, i < n → E (f i) (g i)) : E (bs f n) (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simpa [bs] using e0
  | succ n ih =>
    exact (Finset.sum_range_succ g n).symm ▸ ePlus
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

end
end Thomson18.LocalMatrix

