import T18.FamilyArithmeticTables

/-! Replay one Gram matrix on a list of 153 sets of permitted endpoint classes.
The sixth signed weight is zero so that the shared six-slot CAP proof applies. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic
open CAP CAP.Enum Finset

def extend (z : Fin 5 → ℤ) (k : Fin 6) : ℕ :=
  if h : k.val < 5 then (z ⟨k.val,h⟩ + 17179869184).toNat else 17179869184

def wide (z : Fin 5 → ℤ) :=
  allBelow (fun k => decide (0 ≤ z (Zonal.Lanes.idx k) + 17179869184)) 5

theorem ext_eq {z : Fin 5 → ℤ} (hz : wide z = true) (k : Fin 5) :
    FactorReplay.weight (extend z) (some k.castSucc) = z k :=
  have h : 0 ≤ z k + 17179869184 := by
    simpa only [Zonal.Lanes.idx,Nat.mod_eq_of_lt k.isLt] using
      of_decide_eq_true ((allBelow_iff _ _).mp hz k.val k.isLt)
  by simp only [FactorReplay.weight,extend,Fin.val_castSucc,dif_pos k.isLt,
    Int.toNat_of_nonneg h,add_sub_cancel_right]

theorem last_eq (z : Fin 5 → ℤ) :
    FactorReplay.weight (extend z) (some (Fin.last 5)) = 0 := by
  simp [FactorReplay.weight, extend]

theorem score_eq {c s : ℕ} (hc : c < 15) (hs : s < 16) (r : Index 5)
    {z : Fin 5 → ℤ} (hz : wide z = true) :
    Zonal.score (fun k => FactorReplay.weight (extend z) (some k))
        (fun k => Leaf.unpack (col c (k.val+1)) (atRow s r)) (Leaf.unpack (col c 0) (atRow s r)) =
    Zonal.score z (prices 5 (familyKnot c s) (familyKnot c (s+1)) r)
      (constant 5 (familyKnot c s) (familyKnot c (s+1)) r) := by
  have e (k : Fin 5) := ratio_eq hc hs r (Nat.succ_lt_succ k.isLt)
  rw [Zonal.score,Fin.sum_univ_castSucc,Zonal.score,ratio_eq hc hs r (by decide : 0 < 6)]
  simp only [last_eq,zero_mul,min_self,zero_add,add_zero,Fin.val_castSucc,ext_eq hz,e,prices,constant]

/-- A hint may choose any of the 192 rows. The mask checks every row
regardless of the quality of the hint. -/
def amount (c : ℕ) (z : Fin 5 → ℤ) (hint : ℕ) :=
  FactorReplay.contribution 192 (col c) (extend z) hint

def test (c : ℕ) (z : Fin 5 → ℤ) (p : ℤ) (hint : ℕ) :=
  frcN (amount c z hint) fun v =>
    Nat.blt v FactorReplay.bad && decide (p ≤ (v:ℤ) - FactorReplay.priceOffset)

theorem test_eq (c : ℕ) (z : Fin 5 → ℤ) (p : ℤ) (hint : ℕ) :
    test c z p hint = (Nat.blt (amount c z hint) FactorReplay.bad &&
        decide (p ≤ (amount c z hint:ℤ) - FactorReplay.priceOffset)) :=
  FactorReplay.force (amount c z hint)
    (fun v => Nat.blt v FactorReplay.bad && decide (p ≤ (v:ℤ) - FactorReplay.priceOffset))

theorem test_sound {c : ℕ} (hc : c < 15) {z : Fin 5 → ℤ} (hz : wide z = true)
    {p : ℤ} {hint : ℕ} (h : test c z p hint = true) : FamilyRows c z p :=
  let ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ((test_eq c z p hint).symm.trans h)
  fun s hs r =>
    have hi : atRow s r < 192 :=
      let hr : r.val < 12 := r.isLt
      by unfold atRow; omega
    let h' := FactorReplay.bound_all (v := extend z) (hint := hint) (col_ok hc)
        (Nat.blt_eq.mp ha) hi
    (of_decide_eq_true hb).trans (h'.trans_eq (score_eq hc hs r hz))

end Thomson18.Whole.Factor.FamilyArithmetic

