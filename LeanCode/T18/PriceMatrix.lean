import T18.PriceMatrixRows
import T18.PriceTwice

/-! Common-neighbour and degree data in one matrix product. -/
noncomputable section
namespace Thomson18.PriceMatrix
open CAP Queue Finset
open PriceCore (cnt bit dv)
set_option maxHeartbeats 420000
set_option maxRecDepth 6000
set_option Elab.async false


theorem dot_eq (a d : ℕ) (ha : Sweep.Symmetric a) (i j : Vertex) :
    commonTerms a d i.val j.val =
      18 * (d*d) + d * (dv a i.val + dv a j.val) + cnt a i.val j.val := by
  have ht (k : ℕ) (hk : k < 18) : bit a k i.val * bit a k j.val =
      bits (PriceCore.joint a i.val j.val) k := by
    have hs (u : Vertex) : bit a k u.val = bit a u.val k :=
      PriceTwice.bit_comm ha (⟨k,hk⟩ : Vertex) u
    rw [hs i,hs j]
    change bits (PriceCore.atRow a i.val) k * bits (PriceCore.atRow a j.val) k = _
    simp only [PriceCore.joint,Nat.land_eq,bits_as_if,Nat.testBit_and]
    cases (PriceCore.atRow a i.val).testBit k <;> cases (PriceCore.atRow a j.val).testBit k <;> simp
  have hd (u : Vertex) : (∑ k ∈ range 18, bit a k u.val) = dv a u.val := by
    change _ = PriceScan.count18 (PriceCore.atRow a u.val)
    rw [PriceScan.count_spec,pop_sum]
    exact sum_congr rfl fun k hk => PriceTwice.bit_comm ha (⟨k,mem_range.mp hk⟩ : Vertex) u
  have hm : (∑ k ∈ range 18, bit a k i.val * bit a k j.val) = cnt a i.val j.val := by
    change _ = PriceScan.count18 (PriceCore.joint a i.val j.val)
    rw [PriceScan.count_spec,pop_sum]
    exact sum_congr rfl fun k hk => ht k (mem_range.mp hk)
  have a1 (x y : ℕ) : (d+x)*(d+y) = d*d + d*(x+y) + x*y := by ring
  unfold commonTerms
  simp only [a1]
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,
    ← mul_sum,sum_add_distrib,hd,hd,hm]

def tally (d e z a s : ℕ) (i j : Vertex) :=
    (18*(d*d) + d*(dv a i.val + dv a j.val) + cnt a i.val j.val) +
      (e * bit a i.val j.val + z * (if Nat.ble 2 (cnt s i.val j.val) then 1 else 0))

theorem raw_slot (d e z g : ℕ) (hd : d ≤ 128) (he : e ≤ 35) (hz : z ≤ 70)
    (i j : Vertex) :
    slot 19 (build d e z g) (18*i.val+j.val) =
      tally d e z (graph g) (PriceCore.thin (graph g)) i j := by
  let a := graph g
  let q := PriceTwice.mask (PriceLanes.thin a)
  have ha : Sweep.Symmetric a := Sweep.graph_symm g
  have hq : bit q i.val j.val =
      if Nat.ble 2 (cnt (PriceCore.thin a) i.val j.val) then 1 else 0 := by
    have h := PriceTwice.bit_flag (PriceTwice.thin_symm ha) i j
    rw [PriceLanes.thin_eq] at h
    unfold q
    rw [PriceLanes.thin_eq]
    exact h
  have hb : build d e z g = matrix d a + flags e z a q := by
    unfold build
    rw [Wires.force,Wires.force]
    rfl
  rw [hb]
  rw [matrix_eq,flags_eq,block_add,read_block _ (fun i _ j _ => bounded a q d e z i j hd he hz)]
  simp only [dot_eq a d ha i j,markedTerms,hq,tally]
  rfl

theorem table_slot (g : ℕ) (i j : Vertex) :
    let a := graph g
    let s := PriceCore.thin a
    slot 19 (table g) (18*i.val+j.val) =
      294912 + 128*(dv a i.val+dv a j.val) + cnt a i.val j.val +
        (32 * bit a i.val j.val + 64 * (if Nat.ble 2 (cnt s i.val j.val) then 1 else 0)) :=
  raw_slot 128 32 64 g (by decide) (by decide) (by decide) i j

theorem key (g : ℕ) (i j : Vertex)
    (hd : 8 ≤ dv (graph g) i.val + dv (graph g) j.val) :
    let a := graph g
    let s := PriceCore.thin a
    Nat.sub (slot 19 (table g) (18*i.val+j.val)) 295936 =
      (cnt a i.val j.val + 32 * bit a i.val j.val +
       64 * (if Nat.ble 2 (cnt s i.val j.val) then 1 else 0)) +
        128 * (dv a i.val + dv a j.val - 8) := by
  dsimp only
  rw [Nat.sub_eq,table_slot g i j]
  omega

theorem price_key (g : ℕ) (i j : Vertex)
    (hd : 8 ≤ dv (graph g) i.val + dv (graph g) j.val) :
    Nat.sub (slot 19 (pricing g) (18*i.val+j.val)) 868 =
      PriceCore.index (graph g) (PriceCore.thin (graph g)) i.val j.val := by
  rw [Nat.sub_eq,pricing,raw_slot 7 35 70 g (by decide) (by decide) (by decide) i j]
  simp only [tally,PriceCore.index,Nat.add_eq,Nat.mul_eq,Nat.sub_eq]
  split <;> omega

#print axioms table_slot
#print axioms key
#print axioms price_key
end Thomson18.PriceMatrix
