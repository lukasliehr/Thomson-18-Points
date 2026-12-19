import T18.TreeOrdered
import T18.QueueReduction

/-! The rational domains used at the roots of all three families of trees.
The formula depends solely on the complete source graph and the family.
No rounding is done before converting product endpoints to chord lengths. -/
namespace Thomson18.Tree
noncomputable section
open scoped RealInnerProductSpace Classical
open Finset Queue

def commonSet (z : Nat) (i j : Label) :=
  univ.filter fun k => edge z i k = true ∧ edge z j k = true

def sparse (z : Nat) (i j : Label) : Prop :=
  edge z i j = true ∧ (commonSet z i j).card ≤ 1

def sparseSet (z : Nat) (i j : Label) :=
  univ.filter fun k => sparse z i k ∧ sparse z j k

theorem commonSet_eq {Y : Configuration} {z : Nat} (h : Realizes Y z) (i j : Label) :
    commonSet z i j = both Y i j := by
  ext k
  simp [commonSet, both, h _ _]

theorem sparseSet_eq {Y : Configuration} {z : Nat} (h : Realizes Y z) (i j : Label) :
    sparseSet z i j = thinBoth Y i j := by
  ext k
  exact ⟨fun hk => Finset.mem_filter.mpr <| by
      simpa only [sparse, thin, commonSet_eq h, h _ _] using
        (Finset.mem_filter.mp (show k ∈ sparseSet z i j from hk)),
    fun hk => Finset.mem_filter.mpr <| by
      simpa only [sparse, thin, commonSet_eq h, h _ _] using
        (Finset.mem_filter.mp (show k ∈ thinBoth Y i j from hk))⟩

def commonLow (c : Nat) : ℝ :=
  if c = 0 then -1 else 2*(c:ℝ)*(37/100)^2 / (1 + ((c:ℝ)-1)*(744/1000)) - 1

def edgeLow (f : Family) (c : Nat) : ℝ :=
  if f = .transfer then (if c = 0 then 56/100 else 37/100)
  else if c = 0 then 60/100 else if c = 1 then 45/100 else 37/100

def nonedgeHigh (f : Family) (c d : Nat) : ℝ :=
  if f = .transfer then (if c = 0 then -8/100 else 37/100)
  else if c = 0 then -18/100 else if c = 1 then 25/100 else if 2 ≤ d then 37/100
  else if f = .strong then 35/100 else 36/100

def interval (s : Ticket) (i j : Label) : ℝ × ℝ :=
  let c := (commonSet s.source i j).card
  if edge s.source i j then (edgeLow s.family c,744/1000)
  else (commonLow c,nonedgeHigh s.family c (sparseSet s.source i j).card)

theorem count_bound {Y : Configuration} (ha : Admissible Y) (hb : Geometric Y) (i j : Label) :
    commonLow (both Y i j).card ≤ ⟪Y i, Y j⟫ :=
  if hz : (both Y i j).card = 0 then
    have h : |⟪Y i,Y j⟫| ≤ 1 := by
      simpa only [ha.2,one_mul] using abs_real_inner_le_norm (Y i) (Y j)
    by simpa [commonLow,hz] using (abs_le.mp h).1
  else
    let c := (both Y i j).card
    have hc : (0:ℝ) < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have hd : 0 < 1+((c:ℝ)-1)*(744/1000) := by linarith only [hc]
    have hle : 2*(c:ℝ)*(37/100)^2 ≤ (⟪Y i,Y j⟫+1)*(1+((c:ℝ)-1)*(744/1000)) :=
      le_of_mul_le_mul_left (a := (c:ℝ))
        (by linear_combination (1/2) * common_cs ha hb.cap i j) hc
    by simpa only [commonLow,if_neg hz,sub_le_iff_le_add] using (div_le_iff₀ hd).mpr hle

theorem edge_bound {Y : Configuration} (hb : Geometric Y) {i j : Label}
    (he : Contact Y i j) (f : Family) :
    edgeLow f (both Y i j).card ≤ ⟪Y i,Y j⟫ := by
  have h := edge_lower hb he
  norm_num [edgeLow] at h ⊢
  split_ifs at h ⊢ <;> linarith only [h]

theorem nonedge_bound {Y : Configuration} (hb : Geometric Y) {i j : Label}
    (hne : i ≠ j) (he : ¬Contact Y i j) (f : Family) :
    ⟪Y i,Y j⟫ ≤ nonedgeHigh f (both Y i j).card (thinBoth Y i j).card := by
  have h := nonedge_upper hb hne he
  norm_num [nonedgeHigh, Nat.ble_eq] at h ⊢
  split_ifs at h ⊢ <;> linarith only [h]

theorem in_interval {Y : Configuration} (ha : Admissible Y) (hb : Geometric Y)
    {s : Ticket} (hr : Realizes Y s.source) {i j : Label} (hne : i ≠ j) :
    (interval s i j).1 ≤ ⟪Y i,Y j⟫ ∧ ⟪Y i,Y j⟫ ≤ (interval s i j).2 :=
  if h : edge s.source i j = true then
    by simpa only [interval, if_pos h, commonSet_eq hr] using
      And.intro (edge_bound hb ((hr i j).mp h) s.family) (hb.cap _ _ hne)
  else
    by simpa only [interval, if_neg h, commonSet_eq hr, sparseSet_eq hr] using
      And.intro (count_bound ha hb i j) (nonedge_bound hb hne (mt (hr i j).mpr h) s.family)

end
end Thomson18.Tree

