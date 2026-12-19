import T18.DrawingEmbedPacked
import CAP.Core.Force

/-! The simultaneous 18-row and 18-column permutation checker.
Adapted from the 17-label switch and shuffle proofs. Each of the nine
17-bit masks specifies disjoint transpositions at a fixed separation.
The stage output is forced once before the following stage. -/
noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex vertex edge)
namespace Thomson18.Generation.Packed.Switch

def swapWord (x d m : Nat) : Nat :=
  let z := Nat.land (Nat.xor x (Nat.shiftRight x d)) m
  Nat.xor x (Nat.xor z (Nat.shiftLeft z d))

def stretch (m : Nat) := Nat.land (Nat.mul m (ones 17 18)) (ones 18 18)

def stage (x d m : Nat) :=
  swapWord (swapWord x d (Nat.mul m (ones 18 18))) (Nat.mul 18 d)
    (Nat.mul (Nat.sub (Nat.shiftLeft 1 18) 1) (stretch m))

def switches := [1,2,4,8,16,8,4,2,1]

def route : List Nat → Nat → Nat → Nat
  | [], _, x => x
  | d::l, p, x => frcN (stage x d (Nat.land 131071 p)) (route l (Nat.shiftRight p 17))

def validMask (d m : Nat) := Nat.blt (Nat.shiftLeft m d) 262144 &&
  Nat.beq (Nat.land (Nat.shiftLeft m d) m) 0

def passes : List Nat → Nat → Bool
  | [], _ => true
  | d::l, p => validMask d (Nat.land 131071 p) && passes l (Nat.shiftRight p 17)



variable {x d m i : ℕ}

theorem swap_forward (hi : m.testBit i = true)
    (lo : d ≤ i → m.testBit (i-d) = false) :
    (swapWord x d m).testBit i = x.testBit (i+d) := by
  change (x ^^^ ((((x ^^^ (x >>> d)) &&& m) ^^^ (((x ^^^ (x >>> d)) &&& m) <<< d)))).testBit i = _
  rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_shiftLeft,
    Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,hi,Nat.testBit_and]
  have h : (decide (i ≥ d) && ((x ^^^ (x >>> d)).testBit (i-d) && m.testBit (i-d))) = false := by
    by_cases t : d ≤ i
    · simp [lo t]
    · simp [show ¬(i ≥ d) from t]
  rw [h,add_comm i]
  cases x.testBit i <;> cases x.testBit (d+i) <;> rfl

theorem swap_back (hi : m.testBit i = false) (lt : d ≤ i)
    (lo : m.testBit (i-d) = true) :
    (swapWord x d m).testBit i = x.testBit (i-d) := by
  change (x ^^^ ((((x ^^^ (x >>> d)) &&& m) ^^^ (((x ^^^ (x >>> d)) &&& m) <<< d)))).testBit i = _
  rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_shiftLeft,
    Nat.testBit_and,hi,Bool.and_false,Nat.testBit_and,lo,Nat.testBit_xor,
    Nat.testBit_shiftRight,Nat.add_sub_of_le lt,decide_eq_true lt]
  cases x.testBit i <;> cases x.testBit (i-d) <;> rfl

theorem swap_idle (hi : m.testBit i = false)
    (lo : d ≤ i → m.testBit (i-d) = false) :
    (swapWord x d m).testBit i = x.testBit i := by
  change (x ^^^ ((((x ^^^ (x >>> d)) &&& m) ^^^ (((x ^^^ (x >>> d)) &&& m) <<< d)))).testBit i = _
  rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_shiftLeft,
    Nat.testBit_and,hi,Bool.and_false,Nat.testBit_and]
  by_cases t : d ≤ i
  · simp [lo t]
  · simp [show ¬(i ≥ d) from t]

theorem general_slot_bit {i j w : ℕ} (hj : j < w) (a : ℕ) :
    (slot w a i).testBit j = a.testBit (w*i+j) := by
  change ((a >>> (w*i)) &&& ((1 <<< w)-1)).testBit j = _
  rw [Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
    decide_eq_true hj,Bool.and_true]

theorem copies {w n k j : ℕ} (hw : 0 < w) (hk : k < n) (hm : m < 2^w) (hj : j < w) :
    (m * ones w n).testBit (w*k+j) = m.testBit j := by
  rw [← general_slot_bit hj,ones_eq w n hw,← packSum_const,
    slot_packSum _ _ _ (fun _ _ => hm) _ hk]

set_option exponentiation.threshold 350 in
theorem stretch_spec (hm : m < 2^17) :
    stretch m = packSum 18 18 (fun i => (m.testBit i).toNat) := by
  let z := m * ones 17 18
  have l : z < 2^(17*18) := by
    unfold z
    rw [ones_eq 17 18 (by decide),←packSum_const]
    exact packSum_lt _ _ _ (fun _ _ => hm)
  have h (k) (hk : k < 18) : z.testBit (18*k) = m.testBit k := by
    by_cases k16 : k < 17
    · rw [show 18*k = 17*k+k by omega]
      exact copies (by decide) hk hm k16
    · have f : k = 17 := by omega
      rw [f,Nat.testBit_lt_two_pow (show z < 2^(18*17) from l),Nat.testBit_lt_two_pow hm]
  have ht : z < 2^(18*18) := by omega
  change z &&& ones 18 18 = _
  rw [ones_eq 18 18 (by decide),← packSum_slot _ _ _ ht,
    packSum_and _ _ _ _ (fun _ _ => slot_lt _ _ _) (fun _ _ => by decide)]
  apply packSum_congr
  intro j hj
  have t : (slot 18 z j).testBit 0 = m.testBit j := by
    rw [general_slot_bit (by decide),add_zero,h j hj]
  rw [← t,Nat.and_one_is_mod,Nat.testBit_zero]
  have le := Nat.mod_lt (slot 18 z j) (by decide : 0 < 2)
  rcases (show slot 18 z j % 2 = 0 ∨ slot 18 z j % 2 = 1 by omega) with e|e <;> simp [e]

theorem rows (hm : m < 2^17) (i j : Vertex) :
    ((2^18-1)*stretch m).testBit (18*i.val+j.val) = m.testBit i.val := by
  have h (i) : (2^18-1) * (m.testBit i).toNat < 2^18 := by cases m.testBit i <;> decide
  rw [← general_slot_bit j.isLt,stretch_spec hm,←packSum_mul,
    slot_packSum _ _ _ (fun i _ => h i) _ i.isLt]
  cases m.testBit i.val
  · simp
  · change ((2^18 - 1) * 1).testBit _ = true
    rw [mul_one,Nat.testBit_two_pow_sub_one,decide_eq_true j.isLt]

variable {d m : ℕ}

def peer (d m j : ℕ) :=
  if m.testBit j then j + d
  else if d ≤ j ∧ m.testBit (j-d) then j - d else j

structure StageOK (d m : ℕ) : Prop where
  small : m < 2^17
  legal : validMask d m = true

namespace StageOK

variable (h : StageOK d m)
include h

theorem good {j} (hit : m.testBit j = true) : j + d < 18 := by
  have e : (m <<< d).testBit (j+d) = true := by
    rw [Nat.testBit_shiftLeft];simp [hit]
  have b : m <<< d < 2^18 := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h.legal).1
  by_contra hn
  have le : 2^18 ≤ 2^(j+d) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (b.trans_le le)).symm.trans e)

theorem previous {j} (hit : m.testBit j = true) (l : d ≤ j) :
    m.testBit (j-d) = false := by
  have hz : ((m <<< d) &&& m) = 0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h.legal).2
  have e := congrArg (fun x : ℕ => x.testBit j) hz
  simp [Nat.testBit_and,Nat.testBit_shiftLeft,hit,l] at e
  exact e

theorem returns {j} (hit : m.testBit j = true) : peer d m (j+d) = j := by
  have no : m.testBit (j+d) = false := Bool.eq_false_iff.mpr fun hj => by
    have e := h.previous hj (Nat.le_add_left _ _)
    simp [hit] at e
  simp [peer,no,hit]

theorem bounded (j : Vertex) : peer d m j.val < 18 := by
  unfold peer
  split_ifs with e l
  · exact h.good e
  · exact lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
  · exact j.isLt

theorem inv (j) : peer d m (peer d m j) = j := by
  by_cases hi : m.testBit j = true
  · rw [show peer d m j = j+d by simp [peer,hi]]
    exact h.returns hi
  by_cases e : d ≤ j ∧ m.testBit (j-d)
  · rw [show peer d m j = j-d by simp [peer,hi,e]]
    simp [peer,e.2,Nat.sub_add_cancel e.1]
  simp [peer,hi,e]

def perm : Equiv.Perm Vertex where
  toFun j := ⟨peer d m j.val,h.bounded j⟩
  invFun j := ⟨peer d m j.val,h.bounded j⟩
  left_inv _ := Fin.ext (h.inv _)
  right_inv _ := Fin.ext (h.inv _)

theorem horizontal (X : ℕ) (i j : Vertex) :
    (swapWord X d (m * ones 18 18)).testBit (18*i.val+j.val) =
      X.testBit (18*i.val+(h.perm j).val) := by
  have hm : m < 2^18 := lt_trans h.small (by decide)
  have bit (a : Vertex) : (m * ones 18 18).testBit (18*i.val+a.val) = m.testBit a.val :=
    copies (by decide) i.isLt hm a.isLt
  have lower (t : d ≤ 18*i.val+j.val) :
      (m * ones 18 18).testBit (18*i.val+j.val-d) = true ↔
        d ≤ j.val ∧ m.testBit (j.val-d) = true := by
    by_cases dj : d ≤ j.val
    · rw [Nat.add_sub_assoc dj,copies (by decide) i.isLt hm
        (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt),and_iff_right dj]
    · have ny : ¬(m * ones 18 18).testBit (18*i.val+j.val-d) = true := by
        intro z
        let a := 18*i.val+j.val-d
        have ha : a / 18 < 18 := by unfold a;omega
        have eq : a = 18*(a/18)+a%18 := by omega
        change (m * ones 18 18).testBit a = true at z
        rw [eq,copies (by decide) ha hm (Nat.mod_lt a (by decide))] at z
        have t' := h.good z
        unfold a at t'
        omega
      simp [ny,dj]
  change _ = X.testBit (18*i.val+peer d m j.val)
  rw [peer]
  split_ifs with hi e
  · rw [← add_assoc]
    exact swap_forward ((bit _).trans hi) fun t =>
      Bool.eq_false_iff.mpr fun hit => by
        have a := (lower t).mp hit
        rw [h.previous hi a.1] at a
        exact Bool.false_ne_true a.2
  · rw [← Nat.add_sub_assoc e.1]
    exact swap_back ((bit _).trans (Bool.eq_false_iff.mpr hi)) (by omega)
      ((lower (by omega)).mpr e)
  · exact swap_idle ((bit _).trans (Bool.eq_false_iff.mpr hi))
      fun t => Bool.eq_false_iff.mpr (mt (lower t).mp e)

theorem vertical (X : ℕ) (i j : Vertex) :
    (swapWord X (18*d) ((2^18-1)*stretch m)).testBit (18*i.val+j.val) =
      X.testBit (18*(h.perm i).val+j.val) := by
  have bit := rows h.small i j
  have lower (t : 18*d ≤ 18*i.val+j.val) :
      ((2^18-1)*stretch m).testBit (18*i.val+j.val-18*d) = m.testBit (i.val-d) := by
    let k : Vertex := ⟨i.val-d,by omega⟩
    rw [show 18*i.val+j.val-18*d = 18*k.val+j.val by dsimp [k];omega,rows h.small k j]
  change _ = X.testBit (18*peer d m i.val+j.val)
  rw [peer]
  split_ifs with hi e
  · rw [show 18*(i.val+d)+j.val = 18*i.val+j.val+18*d by omega]
    exact swap_forward (bit.trans hi) fun t => (lower t).trans (h.previous hi (by omega))
  · rw [show 18*(i.val-d)+j.val = 18*i.val+j.val-18*d by omega]
    exact swap_back (bit.trans (Bool.eq_false_iff.mpr hi)) (by omega)
      ((lower (by omega)).trans e.2)
  · exact swap_idle (bit.trans (Bool.eq_false_iff.mpr hi))
      fun t => (lower t).trans (Bool.eq_false_iff.mpr fun a => e ⟨by omega,a⟩)

theorem transform (X : ℕ) (i j : Vertex) :
    (stage X d m).testBit (18*i.val+j.val) =
      X.testBit (18*(h.perm i).val+(h.perm j).val) :=
  (h.vertical (swapWord X d (m * ones 18 18)) i j).trans (h.horizontal _ _ _)

end StageOK

def commonArea (i n : Nat) :=
  let m := Nat.lor (Nat.shiftLeft 1 i) (Nat.shiftLeft 1 n)
  Nat.xor (mask 324) (Nat.lor (Nat.mul m (ones 18 18))
    (Nat.lor (Nat.shiftLeft 262143 (Nat.mul 18 i)) (Nat.shiftLeft 262143 (Nat.mul 18 n))))

def compare (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) (t code : Nat) :=
  frcN (route switches code (matrix t)) fun y =>
  let z := commonArea i.val n
  passes switches code &&
  Nat.beq (Nat.land (matrix q) z) (Nat.land y z) &&
  Nat.beq (slot 18 y i.val) (activeRow i n R s r) &&
  Nat.beq (slot 18 y n) (freshRow i R s r)

theorem route_perm (l : List Nat) (p x : ℕ) (h : passes l p = true) :
    ∃ f : Equiv.Perm Vertex, ∀ i j : Vertex,
      (route l p x).testBit (18*i.val+j.val) = x.testBit (18*(f i).val+(f j).val) := by
  induction l generalizing p x with
  | nil => exact ⟨Equiv.refl _,fun _ _ => rfl⟩
  | cons d l ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    have ok : StageOK d (Nat.land 131071 p) :=
      ⟨lt_of_le_of_lt (show 131071 &&& p ≤ 131071 from Nat.and_le_left) (by decide),ha⟩
    obtain ⟨g,hg⟩ := ih _ (stage x d (Nat.land 131071 p)) hb
    exact ⟨g.trans ok.perm,fun i j => (hg i j).trans (ok.transform _ _ _)⟩

theorem clear_row {i k : ℕ} (ne : i ≠ k) (j : Vertex) :
    (262143 <<< (18*i)).testBit (18*k+j.val) = false := by
  rw [show 262143 = 2^18 - 1 by decide,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases h : 18*k+j.val ≥ 18*i
  · simp only [decide_eq_false (show ¬ (18*k+j.val-18*i < 18) by omega), Bool.and_false]
  · rw [decide_eq_false h,Bool.false_and]

theorem common_bit {i n : ℕ} (hi : i < n) (hn : n < 18) {a b : Vertex}
    (ai : i ≠ a.val) (an : n ≠ a.val) (bi : i ≠ b.val) (bn : n ≠ b.val) :
    (commonArea i n).testBit (18*a.val+b.val) = true := by
  have l : ((1 <<< i) ||| (1 <<< n)) < 2^18 := by
    by_contra h
    obtain ⟨k,hk,t⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (le_of_not_gt h)
    rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow,
      Nat.testBit_two_pow] at t
    simp only [Bool.or_eq_true,decide_eq_true_eq] at t
    omega
  change (mask 324 ^^^ (((1 <<< i) ||| (1 <<< n))*ones 18 18 |||
      ((262143 <<< (18*i)) ||| (262143 <<< (18*n))))).testBit _ = true
  rw [mask_eq,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_or,Nat.testBit_or,
    clear_row ai,clear_row an,copies (by decide) a.isLt l b.isLt,
    Nat.testBit_or,Nat.one_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow,
    Nat.testBit_two_pow,decide_eq_false bi,decide_eq_false bn,
    decide_eq_true (show 18*a.val+b.val < 324 by omega)]
  rfl

variable {q : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : Nat} {t p : Nat}

theorem compare_sound (hq : layout q = true) (ht : layout t = true)
    (hn : n < 18) (hi : i.val < n) (hc : cycles q n i R = true)
    (hp : prefixOK R = true) (hs : s+2 ≤ r) (hr : r < R.d)
    (h : compare q n i R s r t p = true) :
    ∃ f : Equiv.Perm Vertex, ∀ a b, newEdge q n i R s r a b = edge t (f a) (f b) := by
  have he : ∀ (x : ℕ) (f : ℕ → Bool), frcN x f = f x := fun _ _ => rfl
  unfold compare at h
  rw [he] at h
  simp only [Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨valid,maskEq⟩,pivot⟩,new⟩ := h
  obtain ⟨f,eq⟩ := route_perm switches p (matrix t) valid
  have px (j) : newEdge q n i R s r i j = edge t (f i) (f j) := by
    rw [← active_eq hn hi hc hp hs hr,← pivot,slot_bit,eq,layout_bit ht]
  have nx (j) : newEdge q n i R s r (vertex n) j = edge t (f (vertex n)) (f j) := by
    have v : (vertex n).val = n := Nat.mod_eq_of_lt hn
    have y := eq (vertex n) j
    rw [v] at y
    rw [← fresh_eq hn hc hp hs hr,←new,general_slot_bit j.isLt,y,layout_bit ht]
  refine ⟨f,fun a b => ?_⟩
  by_cases ai : a = i
  · rw [ai]; exact px b
  by_cases an : a.val = n
  · have ae : a = vertex n := Fin.ext (by rw [← an];exact (Nat.mod_eq_of_lt a.isLt).symm)
    rw [ae]; exact nx b
  by_cases bi : b = i
  · rw [bi,newEdge_sym,edge_sym]; exact px a
  by_cases bn : b.val = n
  · have be : b = vertex n := Fin.ext (by rw [← bn];exact (Nat.mod_eq_of_lt b.isLt).symm)
    rw [be,newEdge_sym,edge_sym]; exact nx a
  have mm := congrArg (fun y : ℕ => y.testBit (18*a.val+b.val)) maskEq
  change ((matrix q) &&& commonArea i.val n).testBit (18*a.val+b.val) =
    ((route switches p (matrix t)) &&& commonArea i.val n).testBit (18*a.val+b.val) at mm
  rw [Nat.testBit_and,Nat.testBit_and,common_bit hi hn (mt Fin.ext (Ne.symm ai)) (Ne.symm an)
    (mt Fin.ext (Ne.symm bi)) (Ne.symm bn),Bool.and_true,Bool.and_true,
    layout_bit hq,eq,layout_bit ht] at mm
  simpa [newEdge,an,bn,show (a == i) = false by simp [ai],
    show (b == i) = false by simp [bi]] using mm
#print axioms compare_sound
end Thomson18.Generation.Packed.Switch
