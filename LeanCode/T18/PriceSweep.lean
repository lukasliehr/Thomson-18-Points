import T18.PriceDecode
import CAP.Core.PackedLemmas

/-! A bitset sweep for sparse contacts. In each row the low half
marks vertices seen once or more. The high half records two or more
occurrences. This needs no proposed adjacency matrix or count table. -/
noncomputable section
namespace Thomson18.Sweep
open CAP Queue Finset

def atRow (a i : Nat) := Nat.land 262143 (Nat.shiftRight a (Nat.mul 18 i))
def touch (a i k : Nat) :=
  if Nat.beq (bits (atRow a i) k) 1 then atRow a k else 0

def next (s t : Nat) := Nat.lor (Nat.lor s t) (Nat.shiftLeft (Nat.land s t) 18)
def hits (a i : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k s => frcN s fun v => next v (touch a i k))

def light (a i : Nat) :=
  Nat.land (atRow a i) (Nat.xor 262143 (Nat.shiftRight (hits a i 18) 18))
def gather (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k s => Nat.add s (Nat.shiftLeft (f k) (Nat.mul 18 k))) n
def thin (a : Nat) := gather 18 (light a)

def joint (a i j : Nat) := Nat.land (atRow a i) (atRow a j)

theorem row_low (a i : ℕ) : atRow a i = (a >>> (18*i)) % 2^18 :=
  (Nat.and_comm (2^18-1) _).trans (Nat.and_two_pow_sub_one_eq_mod _ 18)

theorem row_rt (a i j : ℕ) (hj : j < 18) :
    (atRow a i).testBit j = a.testBit (18*i+j) := by
  simp only [row_low, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
    Nat.testBit_shiftRight]

theorem away (a i j : ℕ) : (atRow a i).testBit (18+j) = false := by
  rw [row_low, Nat.testBit_mod_two_pow]; simp

def Symmetric (a : Nat) := ∀ i j, i < 18 → j < 18 →
  (atRow a i).testBit j = (atRow a j).testBit i

theorem graph_symm (g : Nat) : Symmetric (Wires.run Wires.code g) :=
  fun i j hi hj =>
    let u : Vertex := ⟨i,hi⟩
    let v : Vertex := ⟨j,hj⟩
    have he : edge g u v = edge g v u := by
      rcases lt_trichotomy i j with h|h|h
      · simp [edge,u,v,Nat.blt_eq,h,h.not_gt]
      · simp [edge,u,v,h]
      · simp [edge,u,v,Nat.blt_eq,h,h.not_gt]
    Bool.eq_iff_iff.mpr ((adjacent_iff _ u v).symm.trans
      ((congrArg (· = true) ((Wires.unpacked g u v).trans (he.trans (Wires.unpacked g v u).symm))).to_iff.trans
        (adjacent_iff _ v u)))

theorem seen {a : ℕ} (ha : Symmetric a) (i j k : ℕ) (hj : j < 18) (hk : k < 18) :
    (touch a i k).testBit j = (joint a i j).testBit k := by
  change (touch a i k).testBit j = (atRow a i &&& atRow a j).testBit k
  rw [Nat.testBit_and]
  by_cases h : (atRow a i).testBit k = true <;>
    simp [touch, Nat.beq_eq, bits_one_iff, h, ha k j hk hj]

theorem touch_low (a i j k : ℕ) : (touch a i k).testBit (18+j) = false := by
  unfold touch; split <;> simp only [away,Nat.zero_testBit]

theorem low (s t j : ℕ) (hj : j < 18) :
    (next s t).testBit j = (s.testBit j || t.testBit j) := by
  simp [next,Nat.testBit_shiftLeft,not_le.mpr hj]

theorem high (s a i k j : ℕ) :
    (next s (touch a i k)).testBit (18+j) =
      (s.testBit (18+j) || (s.testBit j && (touch a i k).testBit j)) := by
  simp [next, touch_low, Nat.testBit_shiftLeft]

theorem next_hits (a i k : ℕ) :
    hits a i (k+1) = next (hits a i k) (touch a i k) := rfl

theorem hits_iff {a : ℕ} (ha : Symmetric a) (i j : ℕ) (hj : j < 18) :
    ∀ n, n ≤ 18 →
      ((hits a i n).testBit j = true ↔ 0 < pop (joint a i j) n) ∧
      ((hits a i n).testBit (18+j) = true ↔ 1 < pop (joint a i j) n)
  | 0, _ => by simp [hits, pop]
  | k+1, hk => by
    have ih := hits_iff ha i j hj k (by omega)
    have p : pop (joint a i j) (k+1) =
        pop (joint a i j) k + bits (joint a i j) k := rfl
    simp only [p, next_hits, high, low _ _ _ hj, seen ha i j k hj hk,
      Bool.or_eq_true_iff, Bool.and_eq_true_iff, ih.1, ih.2, bits_as_if]
    cases he : (joint a i j).testBit k <;> simp [he] <;> omega

theorem gather_eq (f : ℕ → ℕ) : ∀ n, gather n f = packSum 18 n f
  | 0 => by simp [gather,packSum]
  | k+1 => by
    change gather k f + (f k <<< (18*k)) = _
    rw [gather_eq f k, Nat.shiftLeft_eq]; simp only [packSum,sum_range_succ]

theorem light_lt (a i : ℕ) : light a i < 2^18 :=
  Nat.lt_of_le_of_lt Nat.and_le_left ((row_low a i).trans_lt (Nat.mod_lt _ (by decide)))

theorem thin_row (a : ℕ) (i : Vertex) : neighbors (thin a) i = light a i.val :=
  have he : neighbors (thin a) i = slot 18 (thin a) i.val := Nat.and_comm _ _
  he.trans ((congrArg (fun z => slot 18 z i.val) (gather_eq (light a) 18)).trans
    (slot_packSum 18 18 (light a) (fun k _ => light_lt a k) _ i.isLt))

theorem thin_spec {a : ℕ} (ha : Symmetric a) (i j : Vertex) :
    adjacent (thin a) i j = (adjacent a i j && Nat.ble (common a i j) 1) :=
  have hmask : (262143:ℕ).testBit j.val = true := (by decide +kernel :
    ∀ k : Fin 18, (262143:ℕ).testBit k.val = true) j
  have hv : (hits a i.val 18).testBit (18+j.val) = true ↔ 1 < common a i j :=
    (hits_iff ha _ _ j.isLt 18 le_rfl).2
  Bool.eq_iff_iff.mpr (by
    rw [adjacent_iff,thin_row,Bool.and_eq_true,adjacent_iff, Nat.ble_eq]
    simp only [light,Nat.land_eq,Nat.xor_eq,Nat.shiftRight_eq',Nat.testBit_and,
      Nat.testBit_xor, Nat.testBit_shiftRight, hmask, Bool.true_xor, Bool.and_eq_true_iff]
    apply and_congr Iff.rfl
    cases e : (hits a i.val 18).testBit (18+j.val) <;> simp [e] at hv ⊢ <;> omega)

end Thomson18.Sweep
