import T18.FamilyArithmeticIndex

/-! Check the fixed wire program once for all families. The proof uses
the same low-import surface as the individual certificate declarations. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyGroup.Stride
open CAP CAP.Enum Queue FamilyCheck.Parallel
set_option Elab.async false
set_option maxRecDepth 12000

def route (i j : Vertex) :=
  if i < j then Nat.beq (bits triangle (position i j)) 1 &&
    allBelow (fun k => decide (Wires.trace wires (k + position i j) =
      [15*pairNo i j+k])) 15
  else true

set_option maxHeartbeats 2000000

-- One declaration per row keeps intermediate kernel caches bounded.
private theorem row0 : allV (route (vertex 0)) = true := by decide +kernel
private theorem row1 : allV (route (vertex 1)) = true := by decide +kernel
private theorem row2 : allV (route (vertex 2)) = true := by decide +kernel
private theorem row3 : allV (route (vertex 3)) = true := by decide +kernel
private theorem row4 : allV (route (vertex 4)) = true := by decide +kernel
private theorem row5 : allV (route (vertex 5)) = true := by decide +kernel
private theorem row6 : allV (route (vertex 6)) = true := by decide +kernel
private theorem row7 : allV (route (vertex 7)) = true := by decide +kernel
private theorem row8 : allV (route (vertex 8)) = true := by decide +kernel
private theorem row9 : allV (route (vertex 9)) = true := by decide +kernel
private theorem row10 : allV (route (vertex 10)) = true := by decide +kernel
private theorem row11 : allV (route (vertex 11)) = true := by decide +kernel
private theorem row12 : allV (route (vertex 12)) = true := by decide +kernel
private theorem row13 : allV (route (vertex 13)) = true := by decide +kernel
private theorem row14 : allV (route (vertex 14)) = true := by decide +kernel
private theorem row15 : allV (route (vertex 15)) = true := by decide +kernel
private theorem row16 : allV (route (vertex 16)) = true := by decide +kernel
private theorem row17 : allV (route (vertex 17)) = true := by decide +kernel

private theorem prepend (f : Vertex → Bool) (n : Nat) (h : f (vertex n) = true)
    (hp : allBelow (fun i => f (vertex i)) n = true) :
    allBelow (fun i => f (vertex i)) (n+1) = true := by
  change (f (vertex n) && allBelow (fun i => f (vertex i)) n) = true
  exact Bool.and_eq_true_iff.mpr ⟨h,hp⟩

theorem program_ok : allPairs route = true :=
  let f := fun i => allV (route i)
  (prepend f 17 row17
    (prepend f 16 row16
    (prepend f 15 row15
    (prepend f 14 row14
    (prepend f 13 row13
    (prepend f 12 row12
    (prepend f 11 row11
    (prepend f 10 row10
    (prepend f 9 row9
    (prepend f 8 row8
    (prepend f 7 row7
    (prepend f 6 row6
    (prepend f 5 row5
    (prepend f 4 row4
    (prepend f 3 row3
    (prepend f 2 row2
    (prepend f 1 row1
    (prepend f 0 row0
    rfl))))))))))))))))))

theorem bits_test (n k : Nat) : bits n k = 1 ↔ n.testBit k = true := by
  have h : bits n k = n / 2^k % 2 :=
    (Nat.one_and_eq_mod_two _).trans (congrArg (· % 2) (Nat.shiftRight_eq_div_pow _ _))
  rw [h,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]

theorem read_word (w i k : Nat) (hk : k < 15) :
    (masks w i).testBit k = w.testBit (15*i+k) := by
  have h : masks w i = (w >>> (15*i)) % 2^15 :=
    Nat.and_two_pow_sub_one_eq_mod _ 15
  rw [h,Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,Nat.testBit_shiftRight]

theorem column_bit (word : Nat) (i j : Vertex) (hij : i < j) (k : Nat)
    (he : bits (columns word k) (position i j) = 1) :
    Nat.blt k 15 = true ∧ bits (masks word (pairNo i j)) k = 1 := by
  have hp := allPairs_sound program_ok i j
  rw [route,if_pos hij,Bool.and_eq_true] at hp
  by_cases hk : Nat.blt k 15 = true
  · have hx := (allBelow_iff _ _).mp hp.2 k (Nat.blt_eq.mp hk)
    rw [bits_test,columns,if_pos hk,Nat.shiftRight_eq',Nat.testBit_shiftRight,
      Wires.semantics,of_decide_eq_true hx,List.any_cons,List.any_nil,Bool.or_false] at he
    exact ⟨hk,(bits_test _ _).mpr ((read_word _ _ _ (Nat.blt_eq.mp hk)).trans he)⟩
  · rw [bits_test,columns,if_neg hk,Nat.zero_testBit] at he
    exact False.elim (Bool.false_ne_true he)

theorem indexed_ok (w : Nat) (i j : Vertex) : indexed w (columns w) i j = true := by
  by_cases hij : i < j
  · have hp := allPairs_sound program_ok i j
    rw [route,if_pos hij,Bool.and_eq_true] at hp
    simp only [indexed,if_pos hij,hp.1,Bool.true_and,allBelow_iff]
    intro k _
    by_cases h : Nat.beq (bits (columns w k) (position i j)) 1 = true
    · have hc := column_bit w i j hij k (Nat.beq_eq.mp h)
      exact (if_pos h).trans (Bool.and_eq_true_iff.mpr ⟨hc.1,Nat.beq_eq.mpr hc.2⟩)
    · exact if_neg h
  · simp only [indexed,if_neg hij]

theorem checked (w : Nat) : allPairs (indexed w (columns w)) = true :=
  by
    unfold allPairs allV
    rw [allBelow_iff]
    intro i _
    rw [allBelow_iff]
    intro j _
    exact indexed_ok w (vertex i) (vertex j)

#print axioms checked
end Thomson18.Whole.Factor.FamilyGroup.Stride
