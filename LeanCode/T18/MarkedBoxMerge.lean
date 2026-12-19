import T18.MarkedBoxCode

/-! Combining two packed signed power polynomials by a checked linear map.
All slots use the same bias. Integer multiplication of the whole arrays
implements a coefficientwise sum because the checker verifies a carry bound. -/
namespace Thomson18.Marked.Box12.Merge
open CAP CAP.Bernstein Thomson18.Crossing.Separation.Poly Finset
noncomputable section
set_option maxHeartbeats 680000

def check (P : Params) (X Y Z a b : ℕ) : Bool :=
  Nat.ble 1 P.V && dataOk P X && dataOk P Y && dataOk P Z &&
    Nat.blt ((Nat.succ (Nat.add a b)) <<< P.aH) ((1:ℕ) <<< P.V) &&
    Nat.beq (Nat.add (Nat.add (Nat.mul a X) (Nat.mul b Y)) (bias P))
      (Nat.add Z (Nat.mul (Nat.add a b) (bias P)))

theorem linear {P : Params} {X Y Z a b : ℕ} (h : check P X Y Z a b = true)
    (i : ℕ) (hi : i < (P.n+1)*(P.n+1)*(P.n+1)) :
    a * slot P.V X i + b * slot P.V Y i + 2^(P.aH-1) =
      slot P.V Z i + (a+b)*2^(P.aH-1) := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Nat.shiftLeft_eq,
    Nat.add_eq,Nat.mul_eq,Nat.one_mul] at h
  obtain ⟨⟨⟨⟨⟨hv,hx⟩,hy⟩,hz⟩,hb⟩,he⟩ := h
  let x := (data_rep P X hv hx).1
  let y := (data_rep P Y hv hy).1
  let z := (data_rep P Z hv hz).1
  let t := (data_rep P Z hv hz).2
  refine packSum_injective P.V _ (fun j => a*slot P.V X j + b*slot P.V Y j + 2^(P.aH-1))
    (fun j => slot P.V Z j + (a+b)*2^(P.aH-1)) ?_ ?_ ?_ i hi
  · intro j hj
    refine lt_of_le_of_lt ?_ hb
    rw [Nat.succ_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (x.2 j hj))
      (Nat.mul_le_mul_left _ (y.2 j hj))) (t.2 j hj)
  · intro j hj
    refine lt_of_le_of_lt ?_ hb
    rw [Nat.succ_mul,add_comm _ (2^P.aH)]
    exact Nat.add_le_add (z.2 j hj) (Nat.mul_le_mul_left _ (t.2 j hj))
  · simp only [packSum_add,packSum_mul,← x.1,← y.1,← z.1,← t.1]
    exact he

theorem coef_linear {P : Params} {X Y Z a b : ℕ} (h : check P X Y Z a b = true)
    (i : ℕ) (hi : i < (P.n+1)*(P.n+1)*(P.n+1)) :
    (coef P Z i:ℝ) = a*(coef P X i:ℝ)+b*(coef P Y i:ℝ) := by
  have he := congrArg (Nat.cast (R := ℝ)) (linear h i hi)
  simp only [coef,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he ⊢
  linarith only [he]

theorem sound {P : Params} {X Y Z a b : ℕ} (h : check P X Y Z a b = true)
    (x y z : ℝ) :
    pEval P Z x y z = a*pEval P X x y z + b*pEval P Y x y z := by
  simp only [pEval,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  have ht := digit_lt (mem_range.mp hi) (digit_lt (mem_range.mp hj) (mem_range.mp hk))
  rw [← Nat.mul_assoc] at ht
  rw [coef_linear h _ ht]
  ring

#print axioms sound
end
end Thomson18.Marked.Box12.Merge
