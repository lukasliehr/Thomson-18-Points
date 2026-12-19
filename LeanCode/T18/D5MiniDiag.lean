import T18.FactorGram
import Mathlib.Data.Nat.ModEq

/-! Diagonal trace by a single masked residue. All 18 diagonal values
are 40-bit slots, so their sum cannot wrap at 2^800 - 1. -/
noncomputable section
namespace Thomson18.FactorReplay
open CAP Finset
open FactorFast (diagSum cM800 cDIAG)
set_option Elab.async false
set_option exponentiation.threshold 15000
set_option maxHeartbeats 140000

private theorem mask_pack : cDIAG = packSum 800 18 (fun _ => 2^40 - 1) := by
  rw [packSum_const, ← ones_eq 800 18 (by decide)]
  rfl

private theorem diag_bound : cDIAG < 2^(800*18) :=
  mask_pack.trans_lt (packSum_lt 800 18 (fun _ => 2^40-1) (fun _ _ => by decide))

private theorem masked (x : ℕ) :
    x &&& cDIAG = packSum 800 18 (fun i => slot 40 x (20*i)) :=
  have hs (i : ℕ) (hi : i < 18) :
      slot 800 cDIAG i = 2^40-1 :=
    (congrArg (fun y => slot 800 y i) mask_pack).trans
      (slot_packSum 800 18 _ (fun _ _ => by decide) i hi)
  have hh (i : ℕ) (hi : i < 18) : slot 800 (x &&& cDIAG) i = slot 40 x (20*i) := by
    have he : slot 800 (x &&& cDIAG) i = slot 800 x i &&& slot 800 cDIAG i := by
      rw [slot_eq,slot_eq,slot_eq,Nat.and_div_two_pow,Nat.and_mod_two_pow]
    rw [he,hs i hi,Nat.and_two_pow_sub_one_eq_mod,slot_eq,slot_eq,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : (40:ℕ) ≤ 800)),
      show 40*(20*i) = 800*i by omega]
  (packSum_slot 800 18 (x &&& cDIAG) (Nat.and_le_right.trans_lt diag_bound)).symm.trans
    (packSum_congr 800 18 hh)

private theorem residue800 (f : ℕ → ℕ) : ∀ n, packSum 800 n f ≡
    (∑ i ∈ range n, f i) [MOD cM800]
  | 0 => by rw [packSum_zero,sum_range_zero]
  | n+1 =>
    have hb : 2^800 ≡ 1 [MOD cM800] := by decide +kernel
    have h : f n * 2^(800*n) ≡ f n [MOD cM800] := by
      simpa only [pow_mul,one_pow,mul_one] using
        (show f n * (2^800)^n ≡ f n * 1^n [MOD cM800] from (hb.pow n).mul_left (f n))
    by
      rw [packSum,sum_range_succ,sum_range_succ]
      exact (residue800 f n).add h

theorem diagSum_eq (x : ℕ) : diagSum x = diag x :=
  let f := fun i => slot 40 x (20*i)
  have hl : (∑ i ∈ range 18, f i) < cM800 :=
    (sum_le_sum (s := range 18) (f := f) (g := fun _ => 2^40)
      (fun i _ => (slot_lt 40 x (20*i)).le)).trans_lt
      (by rw [sum_const,card_range,smul_eq_mul]; decide +kernel)
  have hmod : x &&& cDIAG ≡ (∑ i ∈ range 18, f i) [MOD cM800] :=
    by rw [masked]; exact residue800 f _
  calc
    _ = (∑ i ∈ range 18, f i) % cM800 := hmod
    _ = _ := (Nat.mod_eq_of_lt hl).trans (addUp_eq 18 f).symm

#print axioms diagSum_eq
end Thomson18.FactorReplay
