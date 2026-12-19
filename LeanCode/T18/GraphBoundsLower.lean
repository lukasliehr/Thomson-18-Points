import T18.GraphBoundsDefs

/-! Summing common neighbours and passing to the biased 10^9 endpoint. -/
noncomputable section
namespace Thomson18.Queue
open scoped RealInnerProductSpace Classical
open Finset


private theorem row_bound {Y : Configuration} (ha : Admissible Y)
    (hc : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 744/1000)
    {s : Finset Label} {k : Label} (hk : k ∈ s) :
    ∑ l ∈ s, ⟪Y k,Y l⟫ ≤ 1 + ((s.card : ℝ) - 1) * (744/1000) :=
  calc
    _ ≤ ∑ l ∈ s, ((744/1000:ℝ) + (if k = l then 1 - 744/1000 else 0)) :=
      sum_le_sum fun l _ =>
        if he : k = l then by simp [he, ha.2]
        else by simpa [he] using hc k l he
    _ = (s.card : ℝ) * (744/1000) + (1 - 744/1000) := by
      simp [sum_add_distrib,hk]
    _ = _ := by ring

theorem sum_vectors_bound {Y : Configuration} (ha : Admissible Y)
    (hc : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 744/1000) (s : Finset Label) :
    ‖∑ k ∈ s, Y k‖^2 ≤ s.card * (1 + ((s.card : ℝ) - 1) * (744/1000)) :=
  calc
    _ = ∑ k ∈ s, ∑ l ∈ s, ⟪Y k,Y l⟫ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]; exact sum_congr rfl fun _ _ => inner_sum _ _ _
    _ ≤ ∑ _k ∈ s, (1 + ((s.card : ℝ) - 1) * (744/1000)) :=
      sum_le_sum fun _ hk => row_bound ha hc hk
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem charge_projection (Y : Configuration) (i j : Label) :
    2 * ((both Y i j).card : ℝ) * (37/100) ≤ ⟪Y i + Y j, ∑ k ∈ both Y i j, Y k⟫ :=
  calc
    _ = ∑ _k ∈ both Y i j, ((37/100:ℝ) + 37/100) := by
      rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ k ∈ both Y i j, ⟪Y i + Y j,Y k⟫ :=
      sum_le_sum fun k hk =>
        have h := (mem_filter.mp hk).2
        (add_le_add h.1.2 h.2.2).trans_eq (inner_add_left (Y i) (Y j) (Y k)).symm
    _ = _ := (inner_sum _ _ _).symm

theorem common_cs {Y : Configuration} (ha : Admissible Y)
    (hc : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 744/1000) (i j : Label) :
    let c := ((both Y i j).card : ℝ)
    (2*c*(37/100))^2 ≤ (1 + 2*⟪Y i,Y j⟫ + 1) * (c*(1 + (c-1)*(744/1000))) :=
  let s := both Y i j
  have hproj := (charge_projection Y i j).trans (real_inner_le_norm _ _)
  have hsq := pow_le_pow_left₀ (by positivity) hproj 2
  have he : ‖Y i + Y j‖^2 = 1 + 2*⟪Y i,Y j⟫ + 1 := by
    simp only [norm_add_sq_real, ha.2, one_pow]
  (hsq.trans_eq (mul_pow _ _ _)).trans ((mul_le_mul_of_nonneg_left
    (sum_vectors_bound ha hc s) (sq_nonneg _)).trans_eq (congrArg (· * _) he))

/-- The quotient in the graph checker is Euclidean integer division.
Only a downward rounding is used for this endpoint. -/
private theorem rounded_of_cs (c : ℕ) (t : ℝ) (hc : 0 < c)
    (hs : (2*(c:ℝ)*(37/100))^2 ≤ (1+2*t+1) * (c*(1+((c:ℝ)-1)*(744/1000)))) :
    (lower c : ℝ) ≤ (t+1)*10^9 :=
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c from hc)
  have hd : 0 < 1000 + 744*((c:ℝ)-1) := by linarith only [hc']
  have ht : 273800000000*(c:ℝ) ≤ (t+1)*10^9*(1000+744*((c:ℝ)-1)) :=
    le_of_mul_le_mul_left (a := (c:ℝ))
      (by linear_combination 500000000000 * hs) (by linarith only [hc'])
  have hg : lower c * (1000 + 744*(c-1)) ≤ 273800000000 * c :=
    Nat.div_mul_le_self _ _
  have hcast : (lower c : ℝ) * (1000 + 744*((c:ℝ)-1)) ≤ 273800000000 * c :=
    by simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hc,Nat.cast_one]
      using (Nat.cast_le (α := ℝ)).mpr hg
  le_of_mul_le_mul_right (hcast.trans ht) hd

theorem common_lower {Y : Configuration} (ha : Admissible Y)
    (hc : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 744/1000) (i j : Label) :
    (lower (both Y i j).card : ℝ) ≤ (⟪Y i,Y j⟫ + 1) * 10^9 :=
  (Nat.eq_zero_or_pos (both Y i j).card).elim
    (fun hz =>
      have hb : |⟪Y i,Y j⟫| ≤ 1 := by
        simpa only [ha.2, one_mul] using abs_real_inner_le_norm (Y i) (Y j)
      calc
        (lower (both Y i j).card : ℝ) = 0 := by simp [hz,lower]
        _ ≤ (⟪Y i,Y j⟫ + 1) * 10^9 := by linarith only [(abs_le.mp hb).1])
    (fun hpos => rounded_of_cs _ _ hpos (common_cs ha hc i j))

end Thomson18.Queue

