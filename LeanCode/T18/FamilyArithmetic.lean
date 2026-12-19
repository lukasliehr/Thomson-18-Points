import T18.FamilyArithmeticReplay
import T18.FamilyArithmeticSample
import T18.FamilyMasks

/-! A single factor and charge vector on all 406 active pair/class combinations
of the first robust degree-five family. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic
open CAP CAP.Enum Queue
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option Elab.async false

def pay := price priceWord
theorem fits : witness < capacity 5 := by decide +kernel

theorem aggregate_exact : aggregate witness priceWord = 8653056054116043523 := by decide +kernel

theorem above : 120084467448 * 2^42 < aggregate witness priceWord / 2^14 * 10^9 := by
  rw [aggregate_exact]
  decide +kernel

theorem row0 : allV (request masks witness priceWord hints 0) = true := by decide +kernel
theorem row1 : allV (request masks witness priceWord hints 1) = true := by decide +kernel
theorem row2 : allV (request masks witness priceWord hints 2) = true := by decide +kernel
theorem row3 : allV (request masks witness priceWord hints 3) = true := by decide +kernel
theorem row4 : allV (request masks witness priceWord hints 4) = true := by decide +kernel
theorem row5 : allV (request masks witness priceWord hints 5) = true := by decide +kernel
theorem row6 : allV (request masks witness priceWord hints 6) = true := by decide +kernel
theorem row7 : allV (request masks witness priceWord hints 7) = true := by decide +kernel
theorem row8 : allV (request masks witness priceWord hints 8) = true := by decide +kernel
theorem row9 : allV (request masks witness priceWord hints 9) = true := by decide +kernel
theorem row10 : allV (request masks witness priceWord hints 10) = true := by decide +kernel
theorem row11 : allV (request masks witness priceWord hints 11) = true := by decide +kernel
theorem row12 : allV (request masks witness priceWord hints 12) = true := by decide +kernel
theorem row13 : allV (request masks witness priceWord hints 13) = true := by decide +kernel
theorem row14 : allV (request masks witness priceWord hints 14) = true := by decide +kernel
theorem row15 : allV (request masks witness priceWord hints 15) = true := by decide +kernel
theorem row16 : allV (request masks witness priceWord hints 16) = true := by decide +kernel
theorem row17 : allV (request masks witness priceWord hints 17) = true := by decide +kernel

theorem scan : check masks witness priceWord hints = true :=
  have h : ∀ i : Vertex, allV (request masks witness priceWord hints i) = true := by
    intro i
    fin_cases i
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
  (allBelow_iff (fun i => allV (request masks witness priceWord hints (vertex i))) 18).mpr fun i _ => h (vertex i)

theorem verified : Bounds masks witness pay := checked scan above

theorem accepted : ∃ w, w < capacity 5 ∧ ∃ p, Bounds masks w p :=
  ⟨witness,fits,pay,verified⟩

#print axioms verified
#print axioms accepted
end Thomson18.Whole.Factor.FamilyArithmetic

