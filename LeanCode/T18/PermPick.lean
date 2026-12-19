import T18.PermVector
import T18.FamilyGroupSound

/-! The 19-bit price vector uses the class-selection circuit on whole
lanes. The guard uses the original one-bit circuit. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector
open CAP Queue FamilyCheck
open FamilyCheck.Parallel (triangle circuit mux_bit)
open PriceMatrix (digit_bit)
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

theorem addr_lt (i j : Vertex) : addr i j < 324 := by
  simp only [addr, Nat.add_eq, Nat.mul_eq]
  omega

theorem tri_bound : triangle < 2^(19*324) := by decide +kernel
theorem tri_small : ∀ k : Fin 324, slot 19 triangle k.val ≤ 1 := by decide +kernel
theorem tri_upper : ∀ i j : Vertex, i < j → slot 19 triangle (addr i j) = 1 := by
  decide +kernel

theorem digit_above (n k : ℕ) (hk : 19 ≤ k) (i : ℕ) :
    (slot 19 n i).testBit k = false :=
  Nat.testBit_lt_two_pow ((slot_lt 19 n i).trans_le (Nat.pow_le_pow_right (by decide) hk))

theorem lane_and (a b k : ℕ) :
    slot 19 (a &&& b) k = slot 19 a k &&& slot 19 b k := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 19
  · rw [digit_bit _ _ _ _ hj,Nat.testBit_and,Nat.testBit_and,
      digit_bit _ _ _ _ hj,digit_bit _ _ _ _ hj]
  · simp only [Nat.testBit_and,digit_above _ _ (le_of_not_gt hj),Bool.and_false]

theorem spread_slot (y : ℕ) (h : y ≤ triangle)
    (s : ∀ k, k < 324 → slot 19 y k ≤ 1) (k : ℕ) (hk : k < 324) :
    slot 19 (524287 * y) k = 524287 * slot 19 y k := by
  have e : packSum 19 324 (slot 19 y) = y := packSum_slot 19 324 y (h.trans_lt tri_bound)
  have bound : ∀ j, j < 324 → 524287 * slot 19 y j < 2^19 :=
    fun j h => (Nat.mul_le_mul_left 524287 (s j h)).trans_lt (by decide)
  have ss := slot_packSum 19 324 (fun j => 524287 * slot 19 y j) bound k hk
  rw [packSum_mul,e] at ss
  exact ss

theorem tri_bit (i j : Vertex) (hij : i < j) :
    triangle.testBit (19*addr i j) = true := by
  rw [← Nat.add_zero (19*addr i j), ← digit_bit _ _ _ _ (by decide : 0 < 19),
    tri_upper i j hij]
  decide

theorem flag_digit (x : ℕ) (i j : Vertex) (hij : i < j) :
    slot 19 (flags x) (addr i j) =
      if x.testBit (19*addr i j) then 524287 else 0 := by
  have hs : ∀ k, k < 324 → slot 19 (triangle &&& x) k ≤ 1 := by
    intro k hk
    rw [lane_and]
    exact Nat.and_le_left.trans (tri_small ⟨k,hk⟩)
  have ht : (slot 19 (triangle &&& x) (addr i j)).testBit 0 = x.testBit (19*addr i j) := by
    rw [digit_bit _ _ _ _ (by decide),Nat.add_zero,Nat.testBit_and,tri_bit i j hij,Bool.true_and]
  rw [flags,Nat.mul_eq,Nat.land_eq,mul_comm,spread_slot _ Nat.and_le_left hs _ (addr_lt i j),← ht]
  have h := hs _ (addr_lt i j)
  generalize slot 19 (triangle &&& x) (addr i j) = u at h ⊢
  interval_cases u <;> decide

theorem flag_bit (i j : Vertex) (hij : i < j) (k : ℕ) (hk : k < 19) (x : ℕ) :
    (flags x).testBit (19*addr i j+k) = x.testBit (19*addr i j) := by
  rw [← digit_bit _ _ _ _ hk,flag_digit x i j hij]
  cases x.testBit (19*addr i j)
  · simp
  · exact (Nat.testBit_two_pow_sub_one 19 k).trans (decide_eq_true hk)

theorem masked (x : ℕ) (i j : Vertex) (hij : i < j) :
    slot 19 (restricted x) (addr i j) = slot 19 x (addr i j) := by
  have h : ∀ j, j < 324 → slot 19 triangle j ≤ 1 := fun j h => tri_small ⟨j,h⟩
  rw [restricted,Nat.land_eq,Nat.mul_eq,lane_and,
    spread_slot _ le_rfl h _ (addr_lt i j),tri_upper _ _ hij,mul_one]
  change slot 19 x (addr i j) &&& (2^19-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (slot_lt _ _ _)]

theorem classify_at (T : ℕ) (i j : Vertex) :
    Parallel.pick (fun k => T.testBit (k+19*addr i j)) id = code T i j := by
  let w := slot 19 T (addr i j)
  have h : Parallel.pick (fun k => T.testBit (k+19*addr i j)) id =
      Parallel.pick (w%2^7).testBit id := by
    apply Parallel.pick_congr
    intro k hk
    rw [Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and]
    unfold w
    rw [digit_bit _ _ _ _ (by omega),Nat.add_comm k]
  exact h.trans ((Parallel.route_table ⟨_,Nat.mod_lt _ (by decide)⟩).trans
    (congrArg (slot 4 mapWord) (Nat.and_two_pow_sub_one_eq_mod w 7)).symm)

theorem picker (T : ℕ) (V : ℕ → ℕ) (i j : Vertex) (hij : i < j) (k : ℕ) (hk : k < 19) :
    (pick T V).testBit (19*addr i j+k) =
      (V (code T i j)).testBit (19*addr i j+k) := by
  rw [← classify_at]
  simp only [pick,mux_bit,flag_bit i j hij k hk,Nat.lor_eq,Nat.testBit_or,Nat.shiftRight_eq',
    Nat.testBit_shiftRight,Parallel.pick,id_eq,zero_add,apply_ite V,ite_apply,
    apply_ite (fun x : ℕ => x.testBit (19*addr i j+k))]

theorem selected (T : ℕ) (V : ℕ → ℕ) (i j : Vertex) (hij : i < j) :
    slot 19 (restricted (pick T V)) (addr i j) = bitPrice V (code T i j) i j := by
  rw [masked _ _ _ hij,bitPrice]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 19
  · rw [digit_bit _ _ _ _ hk,digit_bit _ _ _ _ hk,picker T V i j hij k hk]
  · rw [digit_above _ _ (le_of_not_gt hk),digit_above _ _ (le_of_not_gt hk)]

theorem recognized {T : ℕ} (h : (triangle &&& circuit T allowed) = triangle)
    (i j : Vertex) (hij : i < j) : code T i j < 15 := by
  have e := congrArg (fun z : ℕ => z.testBit (Parallel.position i j)) h
  change (triangle &&& circuit T allowed).testBit (Parallel.position i j) =
    triangle.testBit (Parallel.position i j) at e
  have ht : triangle.testBit (Parallel.position i j) = true := tri_bit i j hij
  rw [Nat.testBit_and,ht,Bool.true_and,FamilyGroup.lane_result] at e
  by_contra hn
  simp only [allowed,Nat.blt_eq,if_neg hn,Nat.zero_testBit,Bool.false_eq_true] at e

#print axioms selected
#print axioms recognized
end Thomson18.Whole.Factor.Permute.Vector
