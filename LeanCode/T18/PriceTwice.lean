import T18.PriceLaneBridge
/-! Compute all sparse common-neighbour tests with the same broadcast
a second time. A single graph-independent proof applies to every column. -/
noncomputable section
namespace Thomson18.PriceTwice
open CAP Whole Queue
set_option Elab.async false
set_option maxHeartbeats 1500000

theorem symm_iff (a : ℕ) :
    Sweep.Symmetric a ↔ ∀ i j : Vertex, adjacent a i j = adjacent a j i := by
  constructor
  · intro h i j
    exact Bool.eq_iff_iff.mpr ((adjacent_iff a i j).trans
      ((congrArg (· = true) (h i j i.isLt j.isLt)).to_iff.trans (adjacent_iff a j i).symm))
  · intro h i j hi hj
    let x : Vertex := ⟨i,hi⟩
    let y : Vertex := ⟨j,hj⟩
    exact Bool.eq_iff_iff.mpr ((adjacent_iff a x y).symm.trans
      ((congrArg (· = true) (h x y)).to_iff.trans (adjacent_iff a y x)))

theorem thin_symm {a : ℕ} (ha : Sweep.Symmetric a) :
    Sweep.Symmetric (PriceLanes.thin a) := by
  rw [PriceLanes.thin_eq, symm_iff]
  intro i j
  have hc : common a i j = common a j i := by
    unfold common
    simp only [Nat.land_eq, Nat.and_comm]
  rw [Sweep.thin_spec ha, Sweep.thin_spec ha, (symm_iff a).mp ha i j, hc]

def mask (s : ℕ) := Nat.shiftRight (PriceLanes.fold s 18) 324

theorem mask_iff {a : ℕ} (ha : Sweep.Symmetric a) (i j : Vertex) :
    (mask a).testBit (18*i.val+j.val) = true ↔ 2 ≤ PriceCore.cnt a i.val j.val := by
  have hc : PriceCore.cnt a i.val j.val = common a i j := PriceScan.count_eq a i j
  rw [mask, Nat.shiftRight_eq', Nat.testBit_shiftRight,
      (PriceLanes.sweep_bits a _ _ i.isLt j.isLt 18 le_rfl).2, hc]
  exact (Sweep.hits_iff ha i.val j.val j.isLt 18 le_rfl).2

theorem bit_flag {a : ℕ} (ha : Sweep.Symmetric a) (i j : Vertex) :
    PriceCore.bit (mask a) i.val j.val =
      if Nat.ble 2 (PriceCore.cnt a i.val j.val) then 1 else 0 := by
  change bits (Sweep.atRow (mask a) i.val) j.val = _
  rw [bits_as_if, Sweep.row_rt _ _ _ j.isLt]
  exact if_congr ((mask_iff ha i j).trans Nat.ble_eq.symm.to_iff) rfl rfl

theorem flat_bit (a : ℕ) (i j : Vertex) :
    bits a (18*i.val+j.val) = PriceCore.bit a i.val j.val := by
  change bits a _ = bits (Sweep.atRow a i.val) j.val
  rw [bits_as_if, bits_as_if, Sweep.row_rt _ _ _ j.isLt]

theorem count_comm (a : ℕ) (i j : Vertex) :
    PriceCore.cnt a i.val j.val = PriceCore.cnt a j.val i.val := by
  change PriceScan.count a i j = PriceScan.count a j i
  simp only [PriceScan.count, Nat.land_eq, Nat.and_comm]

theorem bit_comm {a : ℕ} (ha : Sweep.Symmetric a) (i j : Vertex) :
    PriceCore.bit a i.val j.val = PriceCore.bit a j.val i.val := by
  change bits (Sweep.atRow a i.val) j.val = bits (Sweep.atRow a j.val) i.val
  rw [bits_as_if, bits_as_if, ha _ _ i.isLt j.isLt]

#print axioms mask_iff
#print axioms bit_flag
end Thomson18.PriceTwice
