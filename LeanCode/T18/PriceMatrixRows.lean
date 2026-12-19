import T18.PriceMatrixKernel
import CAP.Core.PackedLemmas

/-! Readout proof for both choices of weights in the packed price matrix.
Every row is an unsigned Kronecker product. A level of the proof only
needs a bound when it extracts a slot. -/
noncomputable section
namespace Thomson18.PriceMatrix
open CAP Queue Finset
open PriceCore (cnt bit dv)
set_option maxHeartbeats 250000
set_option maxRecDepth 12000
set_option Elab.async false
set_option exponentiation.threshold 6400

theorem digit_bit (w t i j : ℕ) (hj : j < w) :
    (slot w t i).testBit j = t.testBit (w*i+j) := by
  rw [slot_eq,Nat.testBit_mod_two_pow]
  simp only [decide_eq_true hj, Bool.true_and,Nat.testBit_div_two_pow, Nat.add_comm j]

theorem repeated (w c : ℕ) (h : 0 < w) :
    c * ones w 18 = packSum w 18 (fun _ => c) := by
  rw [ones_eq w 18 h, packSum_const w 18 c]

theorem scatter_eq (w x : ℕ) (hw : 19 ≤ w) (hx : x < 2^18) :
    scatter w x = packSum w 18 (bits x) := by
  let a := x * ones (w-1) 18
  have ha : a = packSum (w-1) 18 (fun _ => x) := repeated _ _ (by omega)
  have hx' : x < 2^(w-1) := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have ha' : a < 2^(w*18) := by
    rw [ha]
    exact (packSum_lt _ _ _ (fun _ _ => hx')).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  change a &&& ones w 18 = _
  rw [← packSum_slot w 18 a ha',ones_eq w 18 (by omega),
      packSum_and w 18 _ _ (fun _ _ => slot_lt _ _ _) (fun _ _ => Nat.one_lt_two_pow (by omega))]
  apply packSum_congr
  intro j hj
  have he : slot (w-1) a j = x := by
    rw [ha]
    exact slot_packSum _ _ _ (fun _ _ => hx') _ hj
  have hd := digit_bit (w-1) a j j (by omega)
  have hidx : (w-1)*j+j = w*j := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ w by omega)]
  rw [he,hidx] at hd
  have hz : slot w a j &&& 1 = bits (slot w a j) 0 := by
    simp only [bits,Nat.land_eq,Nat.shiftRight_eq',Nat.shiftRight_zero,Nat.and_comm]
  have bb (n j : ℕ) : bits n j = n / 2^j % 2 :=
    (Nat.one_and_eq_mod_two _).trans (congrArg (· % 2) (Nat.shiftRight_eq_div_pow _ _))
  rw [hz, bb, bb,Nat.pow_zero,Nat.div_one]
  have hh := digit_bit w a j 0 (by omega)
  rw [Nat.add_zero,← hd,Nat.testBit_zero,Nat.testBit_eq_decide_div_mod_eq] at hh
  have hh' := Bool.eq_iff_iff.mp hh
  simp only [decide_eq_true_eq] at hh'
  omega

def block (f : ℕ → ℕ → ℕ) := packSum 342 18 fun i => packSum 19 18 (f i)

theorem read_block (f : ℕ → ℕ → ℕ)
    (hf : ∀ i, i < 18 → ∀ j, j < 18 → f i j < 2^19)
    (i j : Vertex) : slot 19 (block f) (18*i.val+j.val) = f i.val j.val := by
  have hx : slot 342 (block f) i.val = packSum 19 18 (f i.val) :=
    slot_packSum 342 18 (fun u => packSum 19 18 (f u))
      (fun u hu => packSum_lt 19 18 (f u) (hf u hu)) _ i.isLt
  have hr : slot 19 (slot 342 (block f) i.val) j.val =
      slot 19 (block f) (18*i.val+j.val) := by
    rw [slot_eq 342]
    change slot 19 (block f / 2^(19*18*i.val) % 2^(19*18)) j.val = _
    rw [slot_mod 19 _ 18 _ j.isLt, Nat.mul_assoc 19 18, slot_div]
  rw [← hr,hx,slot_packSum 19 18 (f i.val) (hf i i.isLt) j.val j.isLt]

theorem block_add (f g : ℕ → ℕ → ℕ) :
    block f + block g = block (fun i j => f i j + g i j) := by
  unfold block
  simp only [packSum_add]

theorem block_total (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ k ∈ range 18, block (f k)) = block (fun i j => ∑ k ∈ range 18, f k i j) := by
  simp only [block, packSum_sum]

theorem outer_eq (d x : ℕ) (hx : x < 2^18) :
    outer d x = block (fun i j => (d + bits x i) * (d + bits x j)) := by
  change (d * ones 342 18 + scatter 342 x) * (d * ones 19 18 + scatter 19 x) = _
  rw [repeated 342 d (by decide),repeated 19 d (by decide),
    scatter_eq 342 _ (by decide) hx, scatter_eq 19 _ (by decide) hx,
    ← packSum_add,← packSum_add]
  unfold block
  simp only [packSum_mul]
  rw [Nat.mul_comm,← packSum_mul]
  exact packSum_congr _ _ fun _ _ => Nat.mul_comm _ _

def commonTerms (a d i j : ℕ) :=
  ∑ k ∈ range 18, (d + bit a k i) * (d + bit a k j)
def markedTerms (a q e z i j : ℕ) :=
  e * bit a i j + z * bit q i j

theorem row_bdd (a i : ℕ) : PriceCore.atRow a i < 2^18 := by
  have he : PriceCore.atRow a i = slot 18 a i := Nat.and_comm _ _
  rw [he]; exact slot_lt _ _ _

theorem sumN_range (f : ℕ → ℕ) : ∀ n, PriceCore.sumN n f = ∑ k ∈ range n, f k
  | 0 => (sum_range_zero _).symm
  | n+1 => (congrArg (· + f n) (sumN_range f n)).trans (sum_range_succ _ _).symm

theorem matrix_sum (u : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ) (h : ∀ k, u k = block (f k)) :
    PriceCore.sumN 18 u = block (fun i j => ∑ k ∈ range 18, f k i j) :=
  (sumN_range u 18).trans ((sum_congr rfl (fun k _ => h k)).trans (block_total f))

theorem matrix_eq (d a : ℕ) : matrix d a = block (commonTerms a d) :=
  matrix_sum (fun k => frcN (PriceCore.atRow a k) (outer d))
    (fun k i j => (d + bit a k i) * (d + bit a k j))
    (fun k => (Wires.force (PriceCore.atRow a k) (outer d)).trans
      (outer_eq d (PriceCore.atRow a k) (row_bdd a k)))

theorem tags_eq (e z x y : ℕ) (hx : x < 2^18) (hy : y < 2^18) :
    tags e z x y = packSum 19 18 (fun j => e * bits x j + z * bits y j) := by
  change e * scatter 19 x + z * scatter 19 y = _
  rw [scatter_eq 19 x (by decide) hx, scatter_eq 19 y (by decide) hy,
    ← packSum_mul,← packSum_mul,← packSum_add]

theorem flags_sum (u : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (h : ∀ k, u k = packSum 19 18 (f k)) :
    PriceCore.sumN 18 (fun k => Nat.shiftLeft (u k) (Nat.mul 342 k)) = block f :=
  (sumN_range _ 18).trans (show (∑ k ∈ range 18, u k <<< (342*k)) =
      ∑ k ∈ range 18, packSum 19 18 (f k) * 2^(342*k) from
    sum_congr rfl fun k _ => by rw [Nat.shiftLeft_eq, h k])

theorem flags_eq (e z a q : ℕ) : flags e z a q = block (markedTerms a q e z) :=
  flags_sum (fun k => tags e z (PriceCore.atRow a k) (PriceCore.atRow q k))
    (markedTerms a q e z) (fun k => tags_eq e z _ _ (row_bdd a k) (row_bdd q k))

theorem bit_le (a i j : ℕ) : bit a i j ≤ 1 :=
  show 1 &&& (PriceCore.atRow a i >>> j) ≤ 1 from Nat.and_le_left

theorem bounded (a q d e z i j : ℕ) (hd : d ≤ 128) (he : e ≤ 35) (hz : z ≤ 70) :
    commonTerms a d i j + markedTerms a q e z i j < 2^19 := by
  have hc : commonTerms a d i j ≤ 18 * (129*129) := by
    calc
      _ ≤ ∑ _k ∈ range 18, (129*129:ℕ) := sum_le_sum fun k _ =>
        Nat.mul_le_mul ((Nat.add_le_add hd (bit_le a k i))) ((Nat.add_le_add hd (bit_le a k j)))
      _ = _ := by simp
  have h1 := Nat.mul_le_mul he (bit_le a i j)
  have h2 := Nat.mul_le_mul hz (bit_le q i j)
  unfold markedTerms
  omega


end Thomson18.PriceMatrix
