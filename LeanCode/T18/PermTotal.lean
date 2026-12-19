import T18.PermVector
import T18.FactorEnergy
import Mathlib.Data.Nat.ModEq

/-! A sum of the 19-bit prices by one residue modulo 2^38 - 1.
Splitting the packed word into even and odd positions makes every
remaining shift a multiple of 38. The residue is a lower bound, so
no carry or wraparound premise is needed. -/

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector
open CAP Queue Finset FamilyCheck.Parallel
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000

private theorem readAnd (w a b i : ℕ) :
    slot w (a &&& b) i = slot w a i &&& slot w b i := by
  rw [slot_eq,slot_eq,slot_eq,Nat.and_div_two_pow,Nat.and_mod_two_pow]

private theorem mask_eq_pack :
    evenMask = packSum 38 162 (fun _ => 2^19 - 1) := by
  rw [packSum_const, ← ones_eq 38 162 (by decide)]
  rfl

private theorem mask_bound : evenMask < 2^(38*162) :=
  mask_eq_pack.trans_lt (packSum_lt 38 162 (fun _ => 2^19-1) (fun _ _ => by decide))

private theorem mask_slot (i : ℕ) (hi : i < 162) : slot 38 evenMask i = 2^19-1 :=
  (congrArg (fun y => slot 38 y i) mask_eq_pack).trans
    (slot_packSum 38 162 (fun _ => 2^19-1) (fun _ _ => by decide) i hi)

private theorem pack_even (x : ℕ) :
    x &&& evenMask = packSum 38 162 (fun i => slot 19 x (2*i)) :=
  have hs (i : ℕ) (hi : i < 162) : slot 38 (x &&& evenMask) i = slot 19 x (2*i) := by
    rw [readAnd,mask_slot i hi,Nat.and_two_pow_sub_one_eq_mod,slot_eq,slot_eq,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : (19:ℕ) ≤ 38)),
        show 19*(2*i) = 38*i by omega]
  (packSum_slot 38 162 (x &&& evenMask) (Nat.and_le_right.trans_lt mask_bound)).symm.trans
    (packSum_congr 38 162 hs)

private theorem pack_odd (x : ℕ) :
    (x >>> 19) &&& evenMask = packSum 38 162 (fun i => slot 19 x (2*i+1)) :=
  have hs (i : ℕ) : slot 19 (x >>> 19) (2*i) = slot 19 x (2*i+1) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (slot_div 19 x 1 (2*i)).trans (congrArg (slot 19 x) (Nat.add_comm 1 (2*i)))
  (pack_even _).trans (packSum_congr 38 162 (fun i _ => hs i))

private theorem residue (f : ℕ → ℕ) : ∀ n, packSum 38 n f ≡
    (∑ i ∈ range n, f i) [MOD 274877906943]
  | 0 => by rw [packSum_zero,sum_range_zero]
  | n+1 =>
    have hb : 2^38 ≡ 1 [MOD 274877906943] := by decide
    have h : f n * 2^(38*n) ≡ f n [MOD 274877906943] := by
      simpa only [pow_mul,one_pow,mul_one] using
        (show f n * (2^38)^n ≡ f n * 1^n [MOD 274877906943] from (hb.pow n).mul_left (f n))
    by
      rw [packSum,sum_range_succ,sum_range_succ]
      exact (residue f n).add h

private theorem blocks (f : ℕ → ℕ) (w : ℕ) :
    ∀ n, (∑ i ∈ range (w*n), f i) = ∑ i ∈ range n, ∑ j ∈ range w, f (w*i+j)
  | 0 => by simp
  | n+1 => by
    rw [Nat.mul_succ, sum_range_add, blocks f w n, sum_range_succ]

private theorem even_odd (f : ℕ → ℕ) :
    (∑ i ∈ range 162, f (2*i)) + (∑ i ∈ range 162, f (2*i+1)) = ∑ i ∈ range 324, f i :=
  have hp (i : ℕ) : (∑ j ∈ range 2, f (2*i+j)) = f (2*i) + f (2*i+1) :=
    by rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,add_zero]
  by simpa only [hp,sum_add_distrib] using (blocks f 2 162).symm

/-- All 324 slots are charged. Higher bits are discarded by evenMask. -/
theorem total_all (x : ℕ) : total x ≤ ∑ i ∈ range 324, slot 19 x i :=
  let f := fun i => slot 19 x (2*i)
  let g := fun i => slot 19 x (2*i+1)
  have he : (x &&& evenMask) ≡ (∑ i ∈ range 162, f i) [MOD 274877906943] :=
    by rw [pack_even]; exact residue f _
  have ho : ((x >>> 19) &&& evenMask) ≡ (∑ i ∈ range 162, g i) [MOD 274877906943] :=
    by rw [pack_odd]; exact residue g _
  have hmod : total x = ((∑ i ∈ range 162, f i) + (∑ i ∈ range 162, g i)) % 274877906943 :=
    he.add ho
  hmod.trans_le ((Nat.mod_le _ _).trans_eq (even_odd (slot 19 x)))

private theorem lower_slots :
    ∀ i j : Vertex, ¬ i < j → slot 19 (524287 * triangle) (18*i.val+j.val) = 0 :=
  by decide +kernel

theorem total_lower (x : ℕ) (hx : x &&& (524287 * triangle) = x) :
    total x ≤ FactorReplay.sum (fun i j => slot 19 x (18*i.val+j.val)) :=
  have hz (i j : Vertex) (h : ¬ i < j) : slot 19 x (18*i.val+j.val) = 0 :=
    calc
      _ = slot 19 (x &&& (524287 * triangle)) (18*i.val+j.val) :=
        congrArg (fun y => slot 19 y (18*i.val+j.val)) hx.symm
      _ = _ := by rw [readAnd,lower_slots i j h,Nat.and_zero]
  calc
    _ ≤ ∑ i ∈ range 324, slot 19 x i := total_all x
    _ = ∑ i ∈ range 18, ∑ j ∈ range 18, slot 19 x (18*i+j) := blocks _ 18 18
    _ = ∑ i : Vertex, ∑ j : Vertex, slot 19 x (18*i.val+j.val) :=
      (sum_congr rfl fun i _ => (Fin.sum_univ_eq_sum_range
        (fun j => slot 19 x (18*i+j)) 18).symm).trans
          (Fin.sum_univ_eq_sum_range (fun i => ∑ j : Vertex, slot 19 x (18*i+j.val)) 18).symm
    _ = _ := by
      rw [FactorReplay.sum_spec]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        if h : i < j then (if_pos h).symm else (hz i j h).trans (if_neg h).symm

#print axioms total_all
#print axioms total_lower
end Thomson18.Whole.Factor.Permute.Vector
