import T18.FamilyBase
import T18.FamilyArithmeticColumns
import T18.FactorBound

/-! Exact Euclidean floor agreement for all 15 codes, including negative
coefficients. Each code has 16 degree-11 segments and 192 rows. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic
open CAP CAP.Enum
set_option maxRecDepth 6000
set_option maxHeartbeats 20000000
set_option Elab.async false

def atRow (s : ℕ) (r : Index 5) := 12*s+r.val

def testTable (c : ℕ) :=
  allBelow (fun k => Leaf.columnOK 192 (col c k)) 7 &&
  allBelow (fun s =>
    let a := familyKnot c s
    let b := familyKnot c (s+1)
    allBelow (fun j =>
      let r : Index 5 := ⟨j % 12, Nat.mod_lt _ (by decide : 0 < 12)⟩
      allBelow (fun i => Leaf.unpack (col c i) (atRow s r) == ratio 5 a b r i) 6) 12) 16

theorem t0 : testTable 0 = true := by decide +kernel
theorem t1 : testTable 1 = true := by decide +kernel
theorem t2 : testTable 2 = true := by decide +kernel
theorem t3 : testTable 3 = true := by decide +kernel
theorem t4 : testTable 4 = true := by decide +kernel
theorem t5 : testTable 5 = true := by decide +kernel
theorem t6 : testTable 6 = true := by decide +kernel
theorem t7 : testTable 7 = true := by decide +kernel
theorem t8 : testTable 8 = true := by decide +kernel
theorem t9 : testTable 9 = true := by decide +kernel
theorem t10 : testTable 10 = true := by decide +kernel
theorem t11 : testTable 11 = true := by decide +kernel
theorem t12 : testTable 12 = true := by decide +kernel
theorem t13 : testTable 13 = true := by decide +kernel
theorem t14 : testTable 14 = true := by decide +kernel

theorem certified : ∀ c : Fin 15, testTable c = true := by
  intro c
  fin_cases c
  · exact t0
  · exact t1
  · exact t2
  · exact t3
  · exact t4
  · exact t5
  · exact t6
  · exact t7
  · exact t8
  · exact t9
  · exact t10
  · exact t11
  · exact t12
  · exact t13
  · exact t14

theorem col_ok {c : ℕ} (hc : c < 15) (i : FactorReplay.Key) :
    Leaf.columnOK 192 (col c (FactorReplay.lookup i)) = true :=
  have hi : FactorReplay.lookup i < 7 :=
    match i with
    | none => by decide
    | some k => Nat.succ_lt_succ k.isLt
  (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp (certified ⟨c,hc⟩)).1 _ hi

theorem ratio_eq {c s : ℕ} (hc : c < 15) (hs : s < 16) (r : Index 5)
    {i : ℕ} (hi : i < 6) :
    Leaf.unpack (col c i) (atRow s r) = ratio 5 (familyKnot c s) (familyKnot c (s+1)) r i :=
  let h := (Bool.and_eq_true_iff.mp (certified ⟨c,hc⟩)).2
  let hr : r.val < 12 := r.isLt
  let h' := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp h s hs) r.val hr
  by simpa only [Nat.mod_eq_of_lt hr] using eq_of_beq ((allBelow_iff _ _).mp h' i hi)

end Thomson18.Whole.Factor.FamilyArithmetic

