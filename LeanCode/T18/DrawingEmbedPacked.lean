import T18.DrawingEmbedBatches
import CAP.Core.PackedLemmas

/-!
# Packed split replies

Adapted from MapFast, MapPrefix, MapRoute, MapPop and MapBank in the
17-site project. Each 156-bit graph6 word has an optional 324-bit
adjacency matrix above it. A forward code may carry an aligned matrix
after its 90 low bits. The cyclic link order carries 18-bit prefix masks.
-/

noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex Code vertex applyCode edge allPairs allV allV_sound allPairs_sound digit upper)
namespace Thomson18.Generation.Packed
def matrix (g : Graph) := Nat.shiftRight g 156
def aligned (p : Code) := Nat.shiftRight p.fwd 90

def layout (g : Graph) := allPairs fun i j =>
  (Nat.beq (slot 1 (matrix g) (18*i.val+j.val)) 1) == edge g i j

theorem layout_bit {g : Graph} (h : layout g = true) (i j : Vertex) :
    (matrix g).testBit (18*i.val+j.val) = edge g i j := by
  rw [← eq_of_beq (allPairs_sound h i j),slot_eq,Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp [Nat.beq_eq]

theorem slot_bit (a : ℕ) (i j : Vertex) :
    (slot 18 a i.val).testBit j.val = a.testBit (18*i.val+j.val) := by
  change ((a >>> (18*i.val)) &&& (2^18-1)).testBit j.val = _
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
    decide_eq_true j.isLt,Bool.and_true]

def gaps (i : Vertex) (n : Nat) : Nat :=
  Nat.xor (Nat.xor (ones 18 18) (Nat.shiftLeft 1 (18*i.val))) (Nat.shiftLeft 1 (18*n))

theorem gap_ordinary (i k : Vertex) (n : Nat) (hk : k ≠ i) (hn : k.val ≠ n) :
    (gaps i n).testBit (18*k.val) = true := by
  have kt : (ones 18 18).testBit (18*k.val) = true := by
    have ht := slot_bit (ones 18 18) k 0
    rw [ones_eq 18 18 (by decide),slot_packSum _ _ _ (by intros;decide) _ k.isLt] at ht
    rw [ones_eq 18 18 (by decide)]
    simpa using ht.symm
  change ((ones 18 18 ^^^ (1 <<< (18 * i.val))) ^^^ (1 <<< (18*n))).testBit _ = true
  have h₁ : 18*i.val ≠ 18*k.val := fun he => hk (Fin.ext (by omega))
  have h₂ : 18*n ≠ 18*k.val := by omega
  simp only [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,kt,
    decide_eq_false h₁,decide_eq_false h₂,Bool.xor_false]

def col (m : Nat) (i : Vertex) (n a : Nat) := Nat.land (Nat.shiftRight a m) (gaps i n)

theorem col_bit (m : Nat) (i k : Vertex) (n a : Nat) (hk : k ≠ i) (hn : k.val ≠ n) :
    (col m i n a).testBit (18*k.val) = a.testBit (18*k.val+m) := by
  change ((a >>> m) &&& gaps i n).testBit (18*k.val) = _
  rw [Nat.testBit_and,gap_ordinary _ _ _ hk hn,Bool.and_true,Nat.testBit_shiftRight,add_comm]

theorem newEdge_sym (q n i R s r) (a b : Vertex) :
    newEdge q n i R s r a b = newEdge q n i R s r b a := by
  unfold newEdge
  dsimp only
  split_ifs with h k
  · rw [show a = b by exact Fin.ext ((beq_iff_eq.mp h).trans (beq_iff_eq.mp k).symm)]
  · rfl
  · rfl
  · rw [edge_sym q a b,Bool.or_comm]

def matrixMatch (q t : Graph) (n : Nat) (i : Vertex) (R : Ring) (s r : Nat) (p : Code) :=
  allV fun j =>
    Nat.beq (slot 18 (aligned p) j.val) (slot 18 (matrix t) (p.fn j).val) &&
    ((j == i) || (j.val == n) ||
      Nat.beq (col (p.fn j).val i n (aligned p)) (col j.val i n (matrix q))) &&
    (newEdge q n i R s r i j == edge t (p.fn i) (p.fn j)) &&
    (newEdge q n i R s r (vertex n) j == edge t (p.fn (vertex n)) (p.fn j))

theorem matrix_sound {q t : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : Nat} {p : Code}
    (hq : layout q = true) (ht : layout t = true)
    (h : matrixMatch q t n i R s r p = true) (a b : Vertex) :
    newEdge q n i R s r a b = edge t (p.fn a) (p.fn b) := by
  have e := allV_sound h
  have row (j) := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (e j)).1).1)
  have pi (j) := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (e j)).1).2
  have pn (j) := eq_of_beq (Bool.and_eq_true_iff.mp (e j)).2
  by_cases ai : a = i
  · rw [ai]; exact pi b
  by_cases an : a.val = n
  · have ae : a = vertex n := Fin.ext (by rw [← an];exact (Nat.mod_eq_of_lt a.isLt).symm)
    rw [ae]; exact pn b
  by_cases bi : b = i
  · rw [bi,newEdge_sym,edge_sym]; exact pi a
  by_cases bn : b.val = n
  · have be : b = vertex n := Fin.ext (by rw [← bn];exact (Nat.mod_eq_of_lt b.isLt).symm)
    rw [be,newEdge_sym,edge_sym]; exact pn a
  have ha := Nat.eq_of_beq_eq_true (row a).1
  have hb : col (p.fn b).val i n (aligned p) = col b.val i n (matrix q) := by
    apply Nat.eq_of_beq_eq_true
    simpa [bi,bn] using (row b).2
  have mm := congrArg (fun m : ℕ => m.testBit (18*a.val)) hb
  rw [col_bit _ _ _ _ _ ai an,col_bit _ _ _ _ _ ai an,layout_bit hq,
    ← slot_bit (aligned p) a (p.fn b),ha,slot_bit,layout_bit ht] at mm
  simpa [newEdge,an,bn,show (a == i) = false by simp [ai],
    show (b == i) = false by simp [bi]] using mm.symm


end Thomson18.Generation.Packed

end


noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex Code vertex applyCode edge allPairs allV allV_sound allPairs_sound digit upper)
namespace Thomson18.Generation.Packed
def plain (g : Graph) := g % 2^156

theorem upper_test (g i j : ℕ) :
    upper g i j = g.testBit (155 - (i + j * (j-1)/2)) := by
  let k := 155 - (i + j*(j-1)/2)
  change Nat.beq (1 &&& (g >>> k)) 1 = g.testBit k
  apply Bool.eq_iff_iff.mpr
  simp [Nat.one_and_eq_mod_two,Nat.beq_eq,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

theorem plain_edge (g : Graph) (i j : Vertex) : edge (plain g) i j = edge g i j := by
  have e (a b : ℕ) : upper (plain g) a b = upper g a b := by
    rw [upper_test,upper_test,plain,Nat.testBit_mod_two_pow,
      decide_eq_true (show 155 - (a + b*(b-1)/2) < 156 by omega),Bool.true_and]
  simp only [edge,e]


end Thomson18.Generation.Packed

end


noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex Code vertex applyCode edge allPairs allV allV_sound allPairs_sound digit upper)
namespace Thomson18.Generation.Packed
inductive Bank where
  | leaf (g : Graph)
  | branch (cut : ℕ) (lo hi : Bank)

def Bank.list : Bank → List Graph
  | .leaf g => [g]
  | .branch _ lo hi => lo.list ++ hi.list

def Bank.count : Bank → ℕ
  | .leaf _ => 1
  | .branch _ lo hi => Nat.add lo.count hi.count

def Bank.good : Bank → Bool
  | .leaf _ => true
  | .branch k lo hi => Nat.beq k lo.count && lo.good && hi.good

def Bank.lookup : Bank → ℕ → Option Graph
  | .leaf g,i => if Nat.beq i 0 then some g else none
  | .branch k lo hi,i => if Nat.blt i k then lo.lookup i else hi.lookup (Nat.sub i k)

theorem Bank.length (b : Bank) : b.list.length = b.count := by
  induction b with
  | leaf => rfl
  | branch _ _ _ l r => rw [list,List.length_append,l,r,count]; rfl

theorem Bank.correct (b : Bank) (h : b.good = true) (j : ℕ) :
    b.lookup j = b.list[j]? := by
  induction b generalizing j with
  | leaf => cases j <;> rfl
  | branch k a b l r =>
    simp only [good,Bool.and_eq_true,Nat.beq_eq] at h
    rw [lookup,list]
    have hk := h.1.1.trans a.length.symm
    by_cases q : j < k
    · rw [if_pos (Nat.blt_eq.mpr q),List.getElem?_append_left (q.trans_eq hk)]
      exact l h.1.2 j
    · rw [if_neg (fun e => q (Nat.blt_eq.mp e)),List.getElem?_append_right]
      · rw [← hk];exact r h.2 _
      · exact hk.symm.trans_le (le_of_not_gt q)

def Bank.layouts : Bank → Bool
  | .leaf g => layout g
  | .branch _ lo hi => lo.layouts && hi.layouts

theorem Bank.layouts_sound (b : Bank) (h : b.layouts = true) : allList layout b.list = true := by
  induction b with
  | leaf g =>
    change layout g = true at h
    exact (allList_iff _ _).mpr fun z hz => (List.mem_singleton.mp hz).symm ▸ h
  | branch k a b ha hb =>
    obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp h
    rw [list,allList_iff]
    exact fun g hg => (List.mem_append.mp hg).elim
      ((allList_iff _ _).mp (ha e) g) ((allList_iff _ _).mp (hb f) g)


end Thomson18.Generation.Packed

end


noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex Code vertex applyCode edge allPairs allV allV_sound allPairs_sound digit upper)
namespace Thomson18.Generation.Packed
def pref (r : Ring) (i : Nat) :=
  slot 18 (Nat.shiftRight r.order.fwd 90) i

def prefixOK (r : Ring) :=
  Nat.beq (pref r 0) 0 && allBelow (fun i =>
    Nat.beq (pref r (Nat.succ i))
      (Nat.lor (pref r i) (Nat.shiftLeft 1 (digit r.order.fwd (vertex i))))) r.d

theorem prefix_bit {R : Ring} (ok : prefixOK R = true) (hp : R.order.valid = true)
    (rd : R.d < 18) (j : Vertex) (k : ℕ) (hk : k ≤ R.d) :
    (pref R k).testBit j.val = Nat.blt (pos R j) k := by
  obtain ⟨zero,h⟩ := Bool.and_eq_true_iff.mp ok
  induction k with
  | zero => rw [Nat.eq_of_beq_eq_true zero]; simp [Bool.eq_false_iff,Nat.blt_eq]
  | succ n ih =>
    have e := Nat.eq_of_beq_eq_true ((allBelow_iff _ _).mp h n hk)
    have hn : n < 18 := Nat.lt_trans hk rd
    have ht : digit R.order.fwd (vertex n) < 18 :=
      Nat.blt_eq.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (allV_sound hp (vertex n))).1).1
    let p := R.order.perm hp
    have he : digit R.order.fwd (vertex n) = (p (vertex n)).val :=
      (Nat.mod_eq_of_lt ht).symm
    have cmp : digit R.order.fwd (vertex n) = j.val ↔ n = pos R j := by
      rw [he, Fin.val_inj, ← Equiv.eq_symm_apply]
      change vertex n = p.symm j ↔ n = (p.symm j).val
      rw [← Fin.val_inj,show (vertex n).val = n from Nat.mod_eq_of_lt hn]
    rw [e]
    change ((pref R n) ||| (1 <<< _)).testBit j.val = _
    rw [Nat.testBit_or, ih (by omega),Nat.one_shiftLeft,Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Nat.blt_eq,decide_eq_true_eq,cmp]
    omega

def activeRow (_i : Vertex) (n : Nat) (R : Ring) (s r : Nat) :=
  Nat.lor (Nat.shiftLeft 1 n) (Nat.xor (pref R R.d) (Nat.xor (pref R r) (pref R (s+1))))

def freshRow (i : Vertex) (R : Ring) (s r : Nat) :=
  Nat.lor (Nat.shiftLeft 1 i.val) (Nat.xor (pref R (r+1)) (pref R s))


end Thomson18.Generation.Packed

end


noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex Code vertex applyCode edge allPairs allV allV_sound allPairs_sound digit upper)
namespace Thomson18.Generation.Packed
theorem ring_pos {q n : Nat} {i : Vertex} {R : Ring} (hc : cycles q n i R = true) (j : Vertex) :
    digit R.order.rev j = pos R j ∧ edge q i j = Nat.blt (digit R.order.rev j) R.d := by
  obtain ⟨t,_⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp t
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).1
  have ok := (Bool.and_eq_true_iff.mp (allV_sound valid j)).1
  have val : pos R j = digit R.order.rev j := Nat.mod_eq_of_lt
    (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).2)
  have hp := (R.order.perm valid).apply_symm_apply j
  change R.order.fn (applyCode R.order.rev j) = j at hp
  exact ⟨val.symm,by
    have et := eq_of_beq (allV_sound b (applyCode R.order.rev j))
    rw [hp] at et
    rw [et,← val];rfl⟩

variable {q : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : Nat}
theorem active_eq (hn : n < 18) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d) (j : Vertex) :
    (activeRow i n R s r).testBit j.val = newEdge q n i R s r i j := by
  have hz := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hz).2
  have hx := prefix_bit hp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hz).1).1
    (hd.trans hn) j
  change ((1 <<< n) ||| (pref R R.d ^^^ (pref R r ^^^ pref R (s+1)))).testBit _ = _
  rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.testBit_xor,
    Nat.testBit_xor,hx _ le_rfl,hx _ hr.le,hx _ (by omega)]
  have hj : edge q i j = Nat.blt (pos R j) R.d :=
    (ring_pos hc j).2.trans (congrArg (fun a => Nat.blt a R.d) (ring_pos hc j).1)
  by_cases he : j.val = n
  · simp [newEdge,hi.ne,he]
  have hn' := Ne.symm he
  by_cases e : j = i
  · subst j
    have k : Nat.blt (pos R i) R.d = false := by rw [← hj];simp [edge]
    have l := Nat.le_of_not_lt (show ¬pos R i < R.d by rw [←Nat.blt_eq,k];decide)
    simp [newEdge,hi.ne,hn',edge,k,show Nat.blt (pos R i) r = false by
      simp [Bool.eq_false_iff,Nat.blt_eq,show ¬pos R i < r by omega],
      show Nat.blt (pos R i) (s+1) = false by simp [Bool.eq_false_iff,Nat.blt_eq,show ¬pos R i < s+1 by omega]]
  simp [newEdge,hi.ne,he,hn',hj,show (j == i) = false by simp [e]]
  have f (a b : ℕ) : Nat.blt a b = decide (a < b) := by
    apply Bool.eq_iff_iff.mpr; rw [Nat.blt_eq,decide_eq_true_eq]
  simp only [f]
  by_cases h : pos R j ≤ s
  · rw [decide_eq_true (show pos R j < R.d by omega),decide_eq_true (show pos R j < r by omega),
      decide_eq_true (show pos R j < s+1 by omega),decide_eq_false (show ¬s < pos R j by omega)]
    rfl
  rw [decide_eq_false (show ¬pos R j < s+1 by omega),decide_eq_true (show s < pos R j by omega)]
  by_cases k : pos R j < r
  · rw [decide_eq_true k,decide_eq_true (show pos R j < R.d by omega)];rfl
  rw [decide_eq_false k];simp

theorem fresh_eq (hn : n < 18) (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d) (j : Vertex) :
    (freshRow i R s r).testBit j.val = newEdge q n i R s r (vertex n) j := by
  have hz := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hz).2
  have hx := prefix_bit hp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hz).1).1
    (hd.trans hn) j
  change ((1 <<< i.val) ||| (pref R (r+1) ^^^ pref R s)).testBit _ = _
  rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.testBit_xor,hx _ (by omega),
    hx _ (by omega),newEdge]
  have eq : ((pos R j).blt (r+1) ^^ (pos R j).blt s) =
      (s.ble (pos R j) && (pos R j).ble r) := by
    by_cases h : pos R j < s
    · rw [Nat.blt_eq.mpr h,Nat.blt_eq.mpr (show pos R j < r+1 by omega),
        Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (not_le.mpr h))]
      rfl
    · rw [Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp h),Nat.ble_eq.mpr (Nat.le_of_not_lt h)]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.xor_false,Bool.true_and,Nat.blt_eq,Nat.ble_eq];omega
  rw [eq,show (vertex n).val = n from Nat.mod_eq_of_lt hn]
  have he : decide (i.val = j.val) = (j == i) := Bool.eq_iff_iff.mpr
    (by rw [decide_eq_true_eq,Fin.val_inj,beq_iff_eq]; exact eq_comm)
  simp [he]


end Thomson18.Generation.Packed

end


noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex Code vertex applyCode edge allPairs allV allV_sound allPairs_sound digit upper)
namespace Thomson18.Generation.Packed
def bit (x k : Nat) := Nat.land 1 (Nat.shiftRight x k)

def digits : Nat := 0xd6cb23b238dab238da8da691b238da8da6918da691691448
def pop6 (z : Nat) := Nat.land 7 (Nat.shiftRight digits (Nat.mul 3 z))
def six (z : Nat) := bit z 0 + bit z 1 + bit z 2 + bit z 3 + bit z 4 + bit z 5
def population (z : Nat) :=
  Nat.add (pop6 (Nat.land 63 z))
    (Nat.add (pop6 (Nat.land 63 (Nat.shiftRight z 6)))
             (pop6 (Nat.land 63 (Nat.shiftRight z 12))))

theorem small_table : allBelow (fun z => Nat.beq (pop6 z) (six z)) 64 = true := by
  decide +kernel

theorem bit_of_test (z j : ℕ) : bit z j = (z.testBit j).toNat := by
  change 1 &&& (z >>> j) = _
  rw [Nat.one_and_eq_mod_two,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_lt (z / 2^j) (show 0 < 2 by decide)
  rcases (show z / 2^j % 2 = 0 ∨ z / 2^j % 2 = 1 by omega) with e|e <;> simp [e]

theorem pop6_bits (z : ℕ) : pop6 (Nat.land 63 z) = six z := by
  have eq := Nat.eq_of_beq_eq_true ((allBelow_iff _ _).mp small_table _
    (show Nat.land 63 z < 64 by exact lt_of_le_of_lt (show 63 &&& z ≤ 63 from Nat.and_le_left) (by decide)))
  rw [eq]
  change six ((2^6-1) &&& z) = _
  simp only [six,bit_of_test,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  rfl

theorem pop18 (z : ℕ) : population z = sumV (fun j => (z.testBit j.val).toNat) := by
  change pop6 (Nat.land 63 z) + (pop6 (Nat.land 63 (z >>> 6)) + pop6 (Nat.land 63 (z >>> 12))) = _
  rw [pop6_bits,pop6_bits,pop6_bits,sumV_eq]
  norm_num [six,Fin.sum_univ_succ,bit_of_test,Nat.testBit_shiftRight]
  omega

def splitRow (q n : Nat) (i : Vertex) (R : Ring) (s r a : Nat) :=
  let p := activeRow i n R s r
  let f := freshRow i R s r
  if Nat.beq a i.val then p
  else if Nat.beq a n then f
  else
    let mask := Nat.xor (Nat.xor 262143 (Nat.shiftLeft 1 i.val)) (Nat.shiftLeft 1 n)
    Nat.lor (Nat.land (slot 18 (matrix q) a) mask)
      (Nat.lor (Nat.shiftLeft (bit p a) i.val) (Nat.shiftLeft (bit f a) n))

variable {q : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : ℕ}

theorem localized (x i j a : ℕ) :
    (bit x a <<< i).testBit j = (decide (i = j) && x.testBit a) := by
  rw [bit_of_test]
  cases h : x.testBit a
  · simp
  · change (1 <<< i).testBit _ = _
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.and_true]

theorem splitRow_bit (hq : layout q = true) (hn : n < 18) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d) (a b : Vertex) :
    (splitRow q n i R s r a.val).testBit b.val = newEdge q n i R s r a b := by
  by_cases ai : a = i
  · subst a
    simp only [splitRow, Nat.beq_refl, ite_true]
    exact active_eq hn hi hc hp hs hr _
  by_cases an : a.val = n
  · rw [splitRow,if_neg (mt (fun e => Fin.ext (Nat.beq_eq.mp e)) ai),if_pos (Nat.beq_eq.mpr an)]
    have ae : a = vertex n := Fin.ext (an.trans (Nat.mod_eq_of_lt hn).symm)
    rw [ae]
    exact fresh_eq hn hc hp hs hr _
  rw [splitRow,if_neg (mt (fun e => Fin.ext (Nat.beq_eq.mp e)) ai),if_neg (mt Nat.beq_eq.mp an)]
  let p := activeRow i n R s r
  let f := freshRow i R s r
  change (((slot 18 (matrix q) a.val) &&& (((2^18-1) ^^^ (1 <<< i.val)) ^^^ (1 <<< n))) |||
    (((bit p a.val) <<< i.val) ||| ((bit f a.val) <<< n))).testBit b.val = _
  rw [Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one,decide_eq_true b.isLt,Nat.one_shiftLeft,Nat.one_shiftLeft,
    Nat.testBit_two_pow,Nat.testBit_two_pow,localized,localized,slot_bit,layout_bit hq]
  by_cases bi : b = i
  · subst b
    simp [hi.ne.symm,p,active_eq hn hi hc hp hs hr,newEdge_sym q n i R s r i a]
  by_cases bn : b.val = n
  · have be : b = vertex n := Fin.ext (bn.trans (Nat.mod_eq_of_lt hn).symm)
    rw [bn,decide_eq_false hi.ne,decide_eq_true rfl,be]
    simp [f,fresh_eq hn hc hp hs hr,newEdge_sym q n i R s r (vertex n) a]
  rw [decide_eq_false (mt Fin.ext (Ne.symm bi)),decide_eq_false (Ne.symm bn)]
  simp [newEdge,an,bn,show (a == i) = false by simp [ai],show (b == i) = false by simp [bi]]

def bounded (q n : Nat) (i : Vertex) (R : Ring) (s r : ℕ) :=
  if Nat.beq n 17 then
    let d := fun i' : Vertex => population (splitRow q n i R s r i'.val)
    allV (fun i => Nat.ble (d i) 11) &&
      Nat.ble (sumV fun i => (d i == 4).toNat) 6 &&
      Nat.ble (sumV fun i => d i - 6) 10
  else true

theorem eligibility (hq : layout q = true) (hn : n < 18) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true) (hs : s+2 ≤ r) (hr : r < R.d) :
    bounded q n i R s r = eligible n (newEdge q n i R s r) := by
  simp only [bounded,eligible,pop18,splitRow_bit hq hn hi hc hp hs hr]


end Thomson18.Generation.Packed

end

noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex Code vertex applyCode edge allPairs allV allV_sound allPairs_sound digit upper)
namespace Thomson18.Generation.Packed

/-- The reply supplies an index in a balanced target dictionary. -/
def answer (b : Bank) (q : Graph) (n : Nat) (i : Vertex) (R : Ring) (s r : Nat) (a : Reply) :=
  (s == a.s) && (r == a.r) && a.perm.valid &&
    (match b.lookup a.idx with
    | none => false
    | some t => matrixMatch q t n i R s r a.perm)

/-- The final-layer degree filter only runs if no image has been proved. -/
def alternatives (b : Bank) (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  cycles q n i R && prefixOK R && allBelow (fun r => allBelow (fun s =>
    !legal R s r || R.replies.any (answer b q n i R s r) ||
      !bounded q n i R s r) r) R.d

def rowOK (b : Bank) (n : Nat) (z : Row) :=
  layout z.g && allBelow (fun i => match z.rings[i]? with
    | none => false
    | some R => alternatives b z.g n (vertex i) R) n

def stageOK (b : Bank) (n : ℕ) (src : List Row) : Bool :=
  Nat.blt n 18 && b.good && b.layouts && allList (rowOK b n) src

variable {b : Bank} {q : Graph} {n : Nat} {i : Vertex}
    {R : Ring} {s r : Nat} {a : Reply}

theorem answer_sound (hb : b.good = true) (hl : b.layouts = true) (hq : layout q = true)
    (h : answer b q n i R s r a = true) : response b.list q n i R s r a = true := by
  rw [answer,Bool.and_eq_true] at h
  rw [response,Bool.and_eq_true,← b.correct hb]
  refine ⟨h.1,?_⟩
  have ha := h.2
  split at ha
  · contradiction
  · rename_i t he
    rw [he]
    have ht := (allList_iff _ _).mp (b.layouts_sound hl) t
      (List.mem_of_getElem? ((b.correct hb _).symm.trans he))
    change allPairs _ = true
    unfold allPairs allV
    exact (allBelow_iff _ _).mpr fun j _ => (allBelow_iff _ _).mpr fun k _ =>
      beq_iff_eq.mpr (matrix_sound hq ht ha _ _)

theorem alternatives_sound (hb : b.good = true) (hl : b.layouts = true)
    (hn : n < 18) (hi : i.val < n) (hq : layout q = true)
    (h : alternatives b q n i R = true) : allSplits b.list q n i R = true := by
  obtain ⟨op,c⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc,hp⟩ := Bool.and_eq_true_iff.mp op
  refine Bool.and_eq_true_iff.mpr ⟨hc,(allBelow_iff _ _).mpr (fun r hr => ?_)⟩
  have ht := (allBelow_iff _ _).mp c r hr
  refine (allBelow_iff _ _).mpr (fun s hs => ?_)
  have he := (allBelow_iff _ _).mp ht s hs
  by_cases leg : legal R s r = true
  · have hsr := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp leg).1
    rw [eligibility hq hn hi hc hp hsr hr] at he
    simp only [leg,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.any_eq_true] at he ⊢
    exact he.elim (fun ⟨a,m,t⟩ => Or.inr ⟨a,m,answer_sound hb hl hq t⟩) Or.inl
  · simp [Bool.eq_false_iff.mpr leg]

theorem row_sound (hb : b.good = true) (hl : b.layouts = true)
    (hn : n < 18) {z : Row} (h : rowOK b n z = true) : checkRow b.list n z = true := by
  obtain ⟨hq,ht⟩ := Bool.and_eq_true_iff.mp h
  refine (allBelow_iff _ _).mpr fun i hi => ?_
  have e := (allBelow_iff _ _).mp ht i hi
  split at e
  · contradiction
  · rename_i R hr
    rw [hr]
    exact alternatives_sound hb hl hn (by rw [vertex];simpa [Nat.mod_eq_of_lt (hi.trans hn)]) hq e

theorem stage_sound {src : List Row} (h : stageOK b n src = true) :
    level n src b.list = true :=
  have ⟨a,l⟩ := Bool.and_eq_true_iff.mp h
  have ⟨c,hb⟩ := Bool.and_eq_true_iff.mp a
  have ⟨lim,hg⟩ := Bool.and_eq_true_iff.mp c
  (allList_iff _ _).mpr fun z hz =>
    row_sound hg hb (Nat.blt_eq.mp lim) ((allList_iff _ _).mp l z hz)

theorem covers_next {src : List Row} (hn : 6 ≤ n) (h : stageOK b n src = true)
    (prev : Covers n ((src.map Row.g).map plain)) : Covers (n+1) (b.list.map plain) :=
  have c : Covers n (src.map Row.g) := fun G e =>
    have ⟨q,hq,p,hp⟩ := prev G e
    have ⟨j,hj,f⟩ := List.mem_map.mp hq
    ⟨j,hj,p,fun i k => (plain_edge j i k).symm.trans ((congrArg
      (fun x => edge x i k) f).trans (hp i k))⟩
  have hi := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1).1
  fun G e =>
    have ⟨q,hq,p,hp⟩ := c.extend ⟨hn,hi⟩ (stage_sound h) G e
    ⟨plain q,List.mem_map.mpr ⟨q,hq,rfl⟩,p,fun i j => (plain_edge q i j).trans (hp i j)⟩

/-- A split table may be proved in separate batches, each with only the
target graphs its own replies actually use. Headers are removed by the
proved bit identity for graph6, before joining to adjacent batches. -/
def Layer (n : ℕ) (src dst : List Graph) : Prop :=
  ∀ g ∈ src, ∃ (rows : List Row) (dictionary : Bank),
    g ∈ (rows.map Row.g).map plain ∧ stageOK dictionary n rows = true ∧
      dictionary.list.map plain ⊆ dst

theorem covers_layer {src dst : List Graph} (hn : 6 ≤ n) (h : Layer n src dst)
    (prev : Covers n src) : Covers (n+1) dst := by
  intro H he
  cases he with
  | start => omega
  | grow hg split fit =>
    obtain ⟨q,hq,p,hp⟩ := prev _ hg
    obtain ⟨rows,dictionary,mem,ok,sub⟩ := h _ hq
    obtain ⟨q',hq',eq⟩ := List.mem_map.mp mem
    have levelOk := stage_sound ok
    have matchQ (i j : Vertex) := ((plain_edge q' i j).symm.trans
      (congrArg (fun a => edge a i j) eq)).trans (hp i j)
    have hi := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ok).1).1).1
    obtain ⟨t,ht,f,ef⟩ := split_sound hi levelOk hq'
      (split q' ⟨p,matchQ⟩ (prefix_of_level levelOk hq')) fit
    exact ⟨plain t,sub (List.mem_map.mpr ⟨t,ht,rfl⟩),f,
      fun i j => (plain_edge t i j).trans (ef i j)⟩

#print axioms covers_layer

#print axioms eligibility
#print axioms stage_sound
#print axioms covers_next
end Thomson18.Generation.Packed
