import T18.DeleteCache
import T18.PriceSweep
import T18.PriceCount

/-!
First-move masks. The price verifier already unpacks a graph6 key to
18 adjacency rows. One extra matrix marks every potential partner
whose current degree is strictly greater than the row index.
-/

noncomputable section
open CAP CAP.Enum Finset
open Thomson18.Queue (Vertex edge vertex bits)
open Thomson18.Generation (sumV sumV_eq)
open Thomson18.PriceScan (count18)
open Thomson18.Sweep (atRow joint)
namespace Thomson18.Deletion.Strip
open Trail (high low grade)

def unpack (g : Graph) := Wires.run Wires.code g
def dv (a i : ℕ) := count18 (atRow a i)

theorem bit_eq (g : Graph) (i j : Vertex) :
    (atRow (unpack g) i.val).testBit j.val = edge g i j :=
  (Bool.eq_iff_iff.mpr (Queue.adjacent_iff _ i j).symm).trans (Wires.unpacked g i j)

theorem joint_eq (g : Graph) (i j k : Vertex) :
    (joint (unpack g) i.val j.val).testBit k.val = (edge g i k && edge g j k) :=
  (Nat.testBit_and _ _ _).trans (congrArg₂ Bool.and (bit_eq g i k) (bit_eq g j k))

theorem count_eq (m : ℕ) (f : Vertex → Bool)
    (h : ∀ j, m.testBit j.val = f j) : count18 m = sumV (fun j => (f j).toNat) :=
  have conv : ∀ b : Bool, (if b then (1:ℕ) else 0) = b.toNat
    | true => rfl
    | false => rfl
  have digit (j : Vertex) : bits m j.val = (f j).toNat :=
    (Queue.bits_as_if _ _).trans ((conv _).trans (congrArg Bool.toNat (h j)))
  calc
    _ = Queue.pop m 18 := PriceScan.count_spec _
    _ = ∑ i ∈ range 18, bits m i := Queue.pop_sum _ _
    _ = ∑ j : Vertex, bits m j.val := (Fin.sum_univ_eq_sum_range (bits m) 18).symm
    _ = ∑ j : Vertex, (f j).toNat := sum_congr rfl fun j _ => digit j
    _ = _ := (sumV_eq _).symm

theorem degree_eq (g : Graph) (i : Vertex) : dv (unpack g) i.val = Rank.degree g i :=
  count_eq _ (edge g i) (bit_eq g i)

theorem common_eq (g : Graph) (i j : Vertex) :
    count18 (joint (unpack g) i.val j.val) = Rank.common g i j :=
  count_eq _ (fun k => edge g i k && edge g j k) (joint_eq g i j)

def strata (a : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun j t =>
    Nat.lor t (Nat.shiftLeft (ones 18 (dv a j)) j)

theorem one_at {d k : ℕ} (h : k < d) : (ones 18 d).testBit (18*k) = true :=
  have hs : slot 18 (ones 18 d) k = 1 :=
    (congrArg (fun q => slot 18 q k) (ones_eq 18 d (by decide))).trans
      (slot_packSum 18 d (fun _ => 1) (fun _ _ => by decide) k h)
  have ht : atRow (ones 18 d) k = 1 := (Nat.and_comm _ _).trans hs
  (Sweep.row_rt _ k 0 (by decide)).symm.trans (congrArg (fun q : ℕ => q.testBit 0) ht)

theorem stripe {a j k : ℕ} (h : k < dv a j) :
    ((ones 18 (dv a j)) <<< j).testBit (18*k+j) = true :=
  have len : j ≤ 18*k+j := Nat.le_add_left _ _
  by simp only [Nat.testBit_shiftLeft,decide_eq_true len,Nat.add_sub_cancel,one_at h,Bool.true_and]

theorem hit (a k : ℕ) (j : Vertex) (h : k < dv a j.val) :
    ∀ n, j.val < n → (strata a n).testBit (18*k+j.val) = true
  | 0,lt => False.elim (Nat.not_lt_zero _ lt)
  | n+1,lt =>
    (Nat.testBit_or _ _ _).trans (Bool.or_eq_true_iff.mpr
      ((Nat.lt_succ_iff_lt_or_eq.mp lt).elim
        (fun le => Or.inl (hit a k j h n le))
        (fun eq => Or.inr (by simpa only [← eq,Nat.shiftLeft_eq'] using stripe h))))

theorem reaches (a k : ℕ) (j : Vertex) (h : k < dv a j.val) :
    (atRow (strata a 18) k).testBit j.val = true :=
  (Sweep.row_rt _ _ _ j.isLt).trans (hit a k j h 18 j.isLt)

/-- A partner of degree d has post-deletion degree d−1.
The required lower bound on this degree is a ceiling division. -/
def gradeFloor (bar a : ℕ) := (bar - 256*a + (255+a)) / (256+a)

theorem gradeFloor_lt {bar a b : ℕ} (hb : 5 ≤ b) (cost : bar ≤ grade a (b-1)) :
    gradeFloor bar a < b :=
  have bound : bar ≤ 256*a + (256+a)*(b-1) :=
    by simpa only [Trail.grade,Nat.mul_add,Nat.add_mul,Nat.add_assoc] using cost
  have last : b*(256+a) = (256+a)*(b-1) + (256+a) :=
    (Nat.mul_comm _ _).trans
      ((congrArg ((256+a)*·) (show b = b-1+1 by omega)).trans (Nat.mul_succ _ _))
  (Nat.div_lt_iff_lt_mul (by omega : 0 < 256+a)).mpr (by omega)

def required (eta four bar a : ℕ) :=
  max (gradeFloor bar a)
    (max (if Nat.ble 6 (four + low a) then 5 else 4)
         (if Nat.blt (8+high a) eta then 6 else 0))

theorem required_lt {eta four bar a b : ℕ} (h : 5 ≤ b)
    (cost : bar ≤ grade a (b-1)) (few : four + low a + low (b-1) ≤ 6)
    (cap : eta ≤ 8 + high a + high (b-1)) :
    required eta four bar a < b :=
  have f : (if Nat.ble 6 (four + low a) then 5 else 4) < b :=
    if e : Nat.ble 6 (four + low a) = true then
      have l := Nat.ble_eq.mp e
      have ne : b ≠ 5 := fun eq =>
        have one : low (b-1) = 1 := by simp [low,eq]
        by omega
      (if_pos e).trans_lt (by omega)
    else (if_neg e).trans_lt (by omega)
  have s : (if Nat.blt (8+high a) eta then 6 else 0) < b :=
    if e : Nat.blt (8+high a) eta = true then
      have l := Nat.blt_eq.mp e
      have more := le_of_not_gt fun lt : b-1 < 6 =>
        have zero : high (b-1) = 0 := if_neg (not_le.mpr lt)
        show False from by omega
      (if_pos e).trans_lt (by omega)
    else (if_neg e).trans_lt (by omega)
  max_lt (gradeFloor_lt h cost) (max_lt f s)

#print axioms reaches
#print axioms required_lt
end Thomson18.Deletion.Strip

