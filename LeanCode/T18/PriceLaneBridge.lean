import T18.PriceLanes
import T18.PriceBridge

/-! An exact version of the 18-row sweep using a single 324-bit broadcast
for each pivot vertex. The proof compares the scan with the row recurrence
at both saturation levels. No certificate of adjacency is required. -/
noncomputable section
namespace Thomson18.PriceLanes
open CAP Queue Whole
set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1800000

theorem row_eq (a i : ℕ) : Sweep.atRow a i = slot 18 a i := Nat.and_comm _ _

theorem col_row (a i k : ℕ) (hi : i < 18) (hk : k < 18) :
    slot 18 (lanes &&& (a >>> k)) i = bits (Sweep.atRow a i) k := by
  have hl : Sweep.atRow lanes i = 1 :=
    (by decide +kernel : ∀ j : Fin 18, Sweep.atRow lanes j.val = 1) ⟨i,hi⟩
  rw [← row_eq, bits_as_if, Sweep.row_rt _ _ _ hk]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 18
  · rw [Sweep.row_rt _ _ _ hj, Nat.testBit_and, ← Sweep.row_rt lanes i j hj, hl,
        Nat.testBit_shiftRight]
    by_cases hz : j = 0
    · subst j
      rw [Nat.add_zero, Nat.add_comm k (18 * i)]
      cases h : a.testBit (18*i+k) <;> simp
    · have hp : (1:ℕ).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      simp only [hp, Bool.false_and]
      split <;> simp [hp]
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj)
    rw [Sweep.away]
    split <;> exact (Nat.testBit_lt_two_pow (by
      have := Nat.one_lt_two_pow (show 18+m ≠ 0 by omega)
      omega)).symm

theorem broadcast_eq (a k : ℕ) (hk : k < 18) :
    broadcast a k = packSum 18 18 (fun i => Sweep.touch a i k) := by
  change Sweep.atRow a k * (lanes &&& (a >>> k)) = _
  have h : (lanes &&& (a >>> k)) < 2^(18*18) :=
    lt_of_le_of_lt Nat.and_le_left (by decide +kernel : lanes < 2^(18*18))
  rw [← packSum_slot 18 18 _ h, ← packSum_mul]
  apply packSum_congr
  intro i hi
  rw [col_row a i k hi hk, Sweep.touch, bits_as_if]
  cases (Sweep.atRow a i).testBit k <;> simp [Nat.beq_eq]

theorem touch_lt (a i k : ℕ) : Sweep.touch a i k < 2^18 := by
  unfold Sweep.touch
  split
  · rw [row_eq]; exact slot_lt _ _ _
  · decide

theorem absent {a : ℕ} (ha : a < 2^324) {j : ℕ} (hj : 324 ≤ j) :
    a.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hj))

theorem broadcast_bit (a i j k : ℕ) (hi : i < 18) (hj : j < 18) (hk : k < 18) :
    (broadcast a k).testBit (18*i+j) = (Sweep.touch a i k).testBit j := by
  rw [← Sweep.row_rt _ _ _ hj, row_eq, broadcast_eq _ _ hk,
    slot_packSum _ _ _ (fun i _ => touch_lt _ i _) _ hi]

theorem sweep_bits (a i j : ℕ) (hi : i < 18) (hj : j < 18) :
    ∀ n, n ≤ 18 →
      (fold a n).testBit (18*i+j) = (Sweep.hits a i n).testBit j ∧
      (fold a n).testBit (324+(18*i+j)) = (Sweep.hits a i n).testBit (18+j)
  | 0, _ => by simp [fold, Sweep.hits]
  | k+1, hk => by
    have ih := sweep_bits a i j hi hj k (by omega)
    have he : fold a (k+1) = extend (fold a k) (broadcast a k) := rfl
    have hb : broadcast a k < 2^324 := by
      rw [broadcast_eq a k hk]
      exact packSum_lt 18 18 _ (fun i _ => touch_lt _ i _)
    have h : 18*i+j < 324 := by omega
    have low (x y : ℕ) : (extend x y).testBit (18*i+j) =
        (x.testBit (18*i+j) || y.testBit (18*i+j)) := by
      simp [extend,Nat.testBit_shiftLeft, not_le.mpr h]
    have high (x : ℕ) : (extend x (broadcast a k)).testBit (324+(18*i+j)) =
        (x.testBit (324+(18*i+j)) || (x.testBit (18*i+j) && (broadcast a k).testBit (18*i+j))) := by
      simp [extend, Nat.testBit_shiftLeft, absent hb (show 324 ≤ 324+(18*i+j) by omega)]
    rw [he,low,high,Sweep.next_hits,Sweep.low _ _ _ hj,Sweep.high,ih.1,ih.2,
        broadcast_bit a i j k hi hj hk]
    exact ⟨rfl,rfl⟩

theorem thin_eq (a : ℕ) : thin a = Sweep.thin a := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 324
  · have low (i k : ℕ) (hi : i < 18) (hk : k < 18) :
        (thin a).testBit (18*i+k) = (Sweep.thin a).testBit (18*i+k) := by
      have hm : keep.testBit (18*i+k) = true :=
        (Nat.testBit_two_pow_sub_one 324 _).trans (decide_eq_true (by omega))
      have hm' : (262143:ℕ).testBit k = true :=
        (Nat.testBit_two_pow_sub_one 18 _).trans (decide_eq_true hk)
      have h := (sweep_bits a i k hi hk 18 le_rfl).2
      rw [← Sweep.row_rt (Sweep.thin a) i k hk, row_eq, Sweep.thin, Sweep.gather_eq,
        slot_packSum _ _ _ (fun i _ => Sweep.light_lt _ i) _ hi]
      simp only [thin, Sweep.light, Nat.land_eq, Nat.xor_eq, Nat.shiftRight_eq',
        Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hm, hm',
        Bool.true_and,Sweep.row_rt _ _ _ hk, h]
    have he := Nat.div_add_mod j 18
    exact he ▸ low (j/18) (j%18) (by omega) (by omega)
  · have hm : keep.testBit j = false := absent (by decide +kernel : keep < 2^324) (by omega)
    have hb : Sweep.thin a < 2^324 := by
      rw [Sweep.thin, Sweep.gather_eq]
      exact packSum_lt 18 18 _ (fun i _ => Sweep.light_lt a i)
    rw [absent hb (by omega)]
    simp only [thin,Nat.land_eq,Nat.testBit_and,hm,Bool.false_and]

theorem sound {xs : List Block} (hg : Group xs) : Cover.PriceAudit xs :=
  PriceCore.sound fun b hb i hi hu => by
    have e : good b i = PriceCore.good b i := by
      unfold good test
      simp only [thin_eq]
      rfl
    exact e ▸ hg b hb i hi hu

#print axioms thin_eq
#print axioms sound
end Thomson18.PriceLanes
