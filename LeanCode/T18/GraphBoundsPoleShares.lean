import T18.GraphBoundsPoleBase
noncomputable section
namespace Thomson18.Crossing.Star
open Finset CAP.Wsos CAP.ThreePoint
open scoped RealInnerProductSpace

open Labelled
open Price (poly)

def corrected (d : Bool) (i j : Label) (u : ℝ) :=
  radial d (pair d i j) u - kernel d i j j u u 1 - kernel d j i i u u 1

def perturb (d : Bool) (p : Fin 3) (u : ℝ) :=
  poly (0 :: if p = 0 then linA d else linB d) (narrow d p u)

def ordinary (d : Bool) (u : ℝ) :=
  poly (0 :: linH d) (coord u)

def amount (d : Bool) (i j : Label) (u : ℝ) (k : Label) :=
  if i = 0 ∨ j = 0 then
    let n := (if pair d i j = 0 then 1 else 0 : ℝ)
    let delta := if k ∈ cluster d then -((17:ℝ) - number d - (1-n)) else number d - n
    (corrected d i j u - z d 2 (pair d i j) u + delta * perturb d (pair d i j) u) / 16
  else if k = 0 then
    ordinary d u + z d 1 1 u - z d (site d i) (site d j) u
  else
    (corrected d i j u - ordinary d u - z d 1 1 u) / 15

def posted (d : Bool) (Y : Configuration) (i j k : Label) :=
  amount d i j ⟪Y i,Y j⟫ k

variable {d : Bool} {Y : Configuration} {i j : Label}

theorem amount_symm (d : Bool) (i j k : Label) (u : ℝ) :
    amount d i j u k = amount d j i u k :=
  have he : corrected d i j u = corrected d j i u := by
    rw [corrected,corrected,pair_symm d i j]; ring
  by
    have h : i = 0 ∨ j = 0 ↔ j = 0 ∨ i = 0 := or_comm
    simp only [amount,he,h,pair_symm d i j,z_symm d (site d i) (site d j)]

def rest (i j : Label) := (univ.erase i).erase j

theorem mem_rest {i j k : Label} : k ∈ rest i j ↔ i ≠ k ∧ j ≠ k := by
  simp [rest,ne_comm,and_comm]

theorem rest_size (h : i ≠ j) : (rest i j).card = 16 :=
  have e : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  by simp only [rest,card_erase_of_mem e,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Label]

theorem rest_l (d : Bool) (h : (0:Label) ≠ j) :
    ((rest 0 j).filter (fun k => k ∈ cluster d)).card =
      number d - (if pair d 0 j = 0 then 1 else 0) :=
  have he : (rest 0 j).filter (fun k => k ∈ cluster d) = (cluster d).erase j :=
    ext fun k => by
      simp only [mem_filter,mem_rest,mem_erase]
      exact ⟨fun ⟨e,hh⟩ => ⟨e.2.symm,hh⟩,fun ⟨e,hh⟩ =>
        ⟨⟨fun t => outside d (t.symm ▸ hh),e.symm⟩,hh⟩⟩
  by
    rw [he]
    by_cases hj : j ∈ cluster d
    · rw [card_erase_of_mem hj,cluster_size]; simp [pair,site,cls,h.symm,hj]
    · rw [erase_eq_of_notMem hj,cluster_size]; simp [pair,site,cls,h.symm,hj]

theorem total_pole (d : Bool) (h : (0:Label) ≠ j) (u : ℝ) :
    ∑ k ∈ rest 0 j, amount d 0 j u k = corrected d 0 j u - z d (site d 0) (site d j) u :=
  let A := corrected d 0 j u - z d 2 (pair d 0 j) u
  let P := perturb d (pair d 0 j) u
  let n := (if pair d 0 j = 0 then 1 else 0 : ℝ)
  have ha : ∀ k, amount d 0 j u k =
      (A + ((number d - n) - (if k ∈ cluster d then 16 else 0)) * P)/16 :=
    fun k => by
      by_cases hk : k ∈ cluster d <;>
        simp only [amount, true_or,ite_true,A,n,hk,ite_false,P] <;> ring
  have hc : (((rest 0 j).filter (fun k => k ∈ cluster d)).card : ℝ) = number d - n :=
    have hn : (if pair d 0 j = 0 then 1 else 0) ≤ number d :=
      by cases d <;> simp only [number] <;> split_ifs <;> norm_num
    by rw [rest_l d h,Nat.cast_sub hn,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have hi : ∑ k ∈ rest 0 j, (if k ∈ cluster d then (16:ℝ) else 0) = (number d - n)*16 :=
    by rw [← sum_filter,sum_const,nsmul_eq_mul,hc]
  have hA : corrected d 0 j u - z d (site d 0) (site d j) u = A :=
    by simp [A,pair,site,cls]
  by rw [hA]; simp only [ha,← sum_div,sum_add_distrib,← sum_mul,sum_sub_distrib,
      hi,sum_const,nsmul_eq_mul,rest_size h,Nat.cast_ofNat]; ring

theorem total_normal (d : Bool) (h : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) (u : ℝ) :
    ∑ k ∈ rest i j, amount d i j u k = corrected d i j u - z d (site d i) (site d j) u :=
  have hz : (0:Label) ∈ rest i j := mem_rest.mpr ⟨hi,hj⟩
  have he : ∀ k ∈ (rest i j).erase 0, amount d i j u k =
      (corrected d i j u - ordinary d u - z d 1 1 u) / 15 := fun k hk =>
    by rw [amount,if_neg (not_or.mpr ⟨hi,hj⟩),if_neg (mem_erase.mp hk).1]
  by
    rw [← sum_erase_add _ (fun k => amount d i j u k) hz, sum_congr rfl he,
      sum_const,nsmul_eq_mul,card_erase_of_mem hz,rest_size h,amount,
      if_neg (not_or.mpr ⟨hi,hj⟩), if_pos rfl]
    norm_num <;> ring

theorem amount_sum (d : Bool) (h : i ≠ j) (u : ℝ) :
    ∑ k ∈ rest i j, amount d i j u k = corrected d i j u - z d (site d i) (site d j) u :=
  if hi : i = 0 then by subst i; exact total_pole d h u
  else if hj : j = 0 then by
    subst j
    have he : rest i 0 = rest 0 i := erase_right_comm
    have hh : corrected d i 0 u = corrected d 0 i u := by
      rw [corrected,corrected,pair_symm d i 0]; ring
    simp only [he,amount_symm d i 0, total_pole d h.symm,hh,z_symm d (site d i) (site d 0)]
  else total_normal d h hi hj u

end Thomson18.Crossing.Star

