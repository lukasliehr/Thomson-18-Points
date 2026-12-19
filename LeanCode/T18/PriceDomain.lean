import T18.Prices
import T18.GraphBoundsHigh
import T18.DrawingDegrees

/-! Transfer the strong and coarse histogram comparisons to actual
contact graphs, including the common-neighbour denominator. -/
noncomputable section
namespace Thomson18.Prices
open Queue Finset
open scoped RealInnerProductSpace Classical

abbrev deg := DrawingCounts.degree
def flag (Y : Configuration) (i j : Label) : ℕ := if Contact Y i j then 1 else 0
def group (strong : Bool) (Y : Configuration) (i j : Label) : ℕ :=
  if strong then (if 2 ≤ (thinBoth Y i j).card then 2 else 1) else 0

def idx (e d c z : ℕ) := c + 7 * (d-8) + 35*e + 70*z

def bins (strong : Bool) (Y : Configuration) : Index :=
  fun i j => idx (flag Y i j) (deg Y i + deg Y j) (both Y i j).card (group strong Y i j)

theorem decode {e d c z : ℕ} (he : e ≤ 1) (hd : 8 ≤ d) (hu : d ≤ 12)
    (hc : c ≤ 6) (hz : z ≤ 2) :
    let v := idx e d c z
    v < 210 ∧ mode v = z ∧ link v = e ∧ degree v = d ∧ common v = c := by
  simp only [idx, mode, link, degree, common] <;> omega

theorem common_le {Y : Configuration} (i j : Label) :
    (both Y i j).card ≤ deg Y i ∧ (both Y i j).card ≤ deg Y j :=
  ⟨card_le_card fun _ h =>
    have e := (mem_filter.mp h).2.1
    DrawingCounts.mem_neighbors.mpr ⟨e.1.symm, (by norm_num; exact e.2)⟩,
   card_le_card fun _ h =>
    have e := (mem_filter.mp h).2.2
    DrawingCounts.mem_neighbors.mpr ⟨e.1.symm, (by norm_num; exact e.2)⟩⟩

theorem group_le (s : Bool) (Y : Configuration) (i j : Label) :
    group s Y i j ≤ 2 := by unfold group; split_ifs <;> decide

theorem flag_le (Y : Configuration) (i j : Label) : flag Y i j ≤ 1 :=
  by unfold flag; split <;> decide

theorem decode_bins (s : Bool) {Y : Configuration} (hd : DrawingCounts.Degrees Y)
    (i j : Label) :
    let v := bins s Y i j
    v < 210 ∧ mode v = group s Y i j ∧ link v = flag Y i j ∧
      degree v = deg Y i + deg Y j ∧ common v = (both Y i j).card :=
  decode (flag_le Y i j) (Nat.add_le_add (hd.lower i) (hd.lower j))
    (Nat.add_le_add (hd.upper i) (hd.upper j))
    ((common_le i j).1.trans (hd.upper i)) (group_le s Y i j)

theorem bins_valid (s : Bool) {Y : Configuration} (hd : DrawingCounts.Degrees Y)
    (hs : Crossing.Scene Y) (i j : Label) : feasible (bins s Y i j) = true :=
  have h := (decode_bins s hd i j).2.2
  have hc := common_le (Y := Y) i j
  have hn := Nat.add_le_add (hd.lower i) (hd.lower j)
  if he : Contact Y i j then
    have ht := edge_two hs he
    by simp only [feasible,h.1,h.2.1,h.2.2,flag,if_pos he,Bool.and_eq_true_iff,
      Bool.or_eq_true_iff,Nat.beq_eq,Nat.ble_eq,deg] <;> omega
  else
    have h₂ := Nat.add_le_add hc.1 hc.2
    by simp [feasible,h.1,h.2.1,h.2.2,flag,he,Nat.beq_eq,Nat.ble_eq] <;> omega

private theorem stronger_cs {c : ℕ} {t : ℝ}
    (hc : 0 < c)
    (hs : (2*(c:ℝ)*(37/100))^2 ≤ (1+2*t+1) * (c*(1+((c:ℝ)-1)*(744/1000)))) :
    (↑(273800*c : ℕ) : ℝ) ≤ (t+1)*1000*((1000+744*(c-1) : ℕ) : ℝ) :=
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c from hc)
  have ht : 273800*(c:ℝ) ≤ (t+1)*1000*(1000+744*((c:ℝ)-1)) :=
    le_of_mul_le_mul_left (a := (c:ℝ))
      (by linear_combination 500000 * hs) (by linarith only [hc'])
  by simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hc,Nat.cast_one] using ht


private theorem edge_inside {Y : Configuration} {i j : Label} (hs : Geometric Y)
    (hp : Contact Y i j) {v z : ℕ} (h : link v = 1) (hc : common v = (both Y i j).card)
    (hg : mode v = z) : Inside v ⟪Y i,Y j⟫ :=
  have h1 := hp.2
  have h2 := hs.cap i j hp.1
  have h0 : common v = 0 → 60/100 < ⟪Y i,Y j⟫ := fun e =>
    (hs.zero i j hp.1 (hc.symm.trans e)).resolve_left (by linarith only [h1])
  have ho : common v = 1 → 45/100 < ⟪Y i,Y j⟫ := fun e =>
    (hs.one i j hp.1 (hc.symm.trans e)).resolve_left (by linarith only [h1])
  by
    by_cases e0 : common v = 0
    · have hh := h0 e0
      by_cases ez : z = 0 <;> norm_num [Inside,loD,loN,hiN,e0,h,hg,ez] <;> constructor <;> linarith
    · by_cases e1 : common v = 1
      · have hh := ho e1
        by_cases ez : z = 0 <;> norm_num [Inside,loD,loN,hiN,e0,e1,h,hg,ez] <;> constructor <;> linarith
      · norm_num [Inside,loD,loN,hiN,e0,e1,h] <;> constructor <;> linarith

private theorem free_upper {Y : Configuration} {i j : Label} (hs : Geometric Y)
    (hne : i ≠ j) (hp : ¬ Contact Y i j) {v : ℕ} (s : Bool)
    (h : link v = 0) (hc : common v = (both Y i j).card)
    (hg : mode v = group s Y i j) : (⟪Y i,Y j⟫ + 1)*1000 ≤ (hiN v : ℝ) :=
  have hu : ⟪Y i,Y j⟫ < 37/100 := lt_of_not_ge fun h' => hp ⟨hne,h'⟩
  if hz : common v = 0 then
    have hx := (hs.zero i j hne (hc.symm.trans hz)).resolve_right (by linarith only [hu])
    by by_cases h0 : mode v = 0 <;> norm_num [hiN,h,hz,h0] <;> linarith
  else if ho : common v = 1 then
    have hx := (hs.one i j hne (hc.symm.trans ho)).resolve_right (by linarith only [hu])
    by by_cases h0 : mode v = 0 <;> norm_num [hiN,h,ho,h0] <;> linarith
  else if h1 : mode v = 1 then
    have hn : ¬2 ≤ (thinBoth Y i j).card := fun e =>
      (by cases s <;> simp [group,e] at hg <;> omega)
    have hx := lt_of_not_ge fun e => hn (hs.high i j hne hp e)
    by norm_num [hiN,h,hz,ho,h1] <;> linarith
  else by
    by_cases h0 : mode v = 0 <;> norm_num [hiN,h,hz,ho,h0,h1] <;> linarith

private theorem free_lower {Y : Configuration} {i j : Label} (ha : Admissible Y)
    (hs : Geometric Y) {v : ℕ} (h : link v = 0) (hc : common v = (both Y i j).card) :
    (loN v : ℝ) ≤ (⟪Y i,Y j⟫+1)*1000*loD v :=
  (Nat.eq_zero_or_pos (both Y i j).card).elim
    (fun hz =>
      have hu : |⟪Y i,Y j⟫| ≤ 1 := by
        simpa [ha.2] using abs_real_inner_le_norm (Y i) (Y j)
      by norm_num [loN,loD,h,hc,hz]; linarith [(abs_le.mp hu).1])
    (fun hpos => by
      simpa only [loN,loD,h,hc,beq_self_eq_true,if_true] using
        stronger_cs hpos (common_cs ha hs.cap i j))

theorem covered (s : Bool) {Y : Configuration} (ha : Admissible Y)
    (hd : DrawingCounts.Degrees Y) (hs : Crossing.Scene Y) (hg : Geometric Y) :
    Covers (bins s Y) Y :=
  fun i j hij =>
    let d := decode_bins s hd i j
    have hc := d.2.2.2.2
    ⟨d.1, bins_valid s hd hs i j,
      if hp : Contact Y i j then
        edge_inside hg hp (d.2.2.1.trans (if_pos hp)) hc d.2.1
      else
        have h := d.2.2.1.trans (show flag Y i j = 0 from if_neg hp)
        ⟨free_lower ha hg h hc,free_upper hg hij.ne hp s h hc d.2.1⟩⟩

#print axioms covered
end Thomson18.Prices
