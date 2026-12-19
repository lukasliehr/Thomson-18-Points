import T18.GlobalTables

/-!
Soundness of the packed degree-five record, with its complete table of 192
Bernstein rows for each pair. The real chord may be any point of its box.
-/
noncomputable section
namespace Thomson18.Zonal.Lanes.First
open Thomson18.Zonal.Basis Finset
open scoped RealInnerProductSpace

theorem common_pos : (0:ℝ) < common := by norm_num [common, grid]

theorem combine {x y r : ℝ} (f : Column) (h : ev x y f = common*r) :
    (∑ j : J, (wt x y j / common) * (f j:ℝ)) = r :=
  calc
    _ = ev x y f / common := by simp only [ev, sum_div, div_mul_eq_mul_div]
    _ = _ := by rw [h, mul_div_cancel_left₀ _ common_pos.ne']

def degree (i : Order) : ℕ := i.val+1

def segmentTable (b : Box) (s : Segment) {r x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y = 1)
    (hr : left b s*x + right b s*y = grid*r) :
    Table degree r (p' b s) (q' b s) where
  w j := wt x y j / common
  d j := den (left b s) (right b s) j
  b j := num (left b s) (right b s) 0 j
  c j i := num (left b s) (right b s) (i.val+1) j
  w_nonneg j := div_nonneg (mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)) common_pos.le
  d_pos j := by exact_mod_cast den_pos b s j
  den := combine _ (ev_den hs hr)
  base := combine _ ((ev_base hs (left b s) (right b s)).trans (mul_one _).symm)
  num i := combine _ (ev_num hs hr i)
  base_lo j := by exact_mod_cast base_low b s j
  lo j i := by exact_mod_cast (bounds b s j i).1
  hi j i := by exact_mod_cast (bounds b s j i).2

theorem barycentric {a b r : ℝ} (ha : a ≤ r) (hb : r ≤ b) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y = 1 ∧ a*x+b*y = r :=
  (ha.trans hb).eq_or_lt.elim
    (fun h => ⟨1,0, zero_le_one, le_rfl, add_zero _, by rw [mul_zero, add_zero, mul_one,
      ha.antisymm (hb.trans_eq h.symm)]⟩)
    (fun h =>
      let hp := (sub_pos.mpr h).ne'
      ⟨(b-r)/(b-a), (r-a)/(b-a),
        div_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h.le),
        div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h.le),
        by rw [← add_div, div_eq_iff hp]; ring,
        by rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hp]; ring⟩)

theorem locate (b : Box) (z : ℝ) (hl : (cut b 0:ℝ) ≤ z) :
    ∀ n : ℕ, z ≤ cut b (n+1) → ∃ i, i ≤ n ∧ (cut b i:ℝ) ≤ z ∧ z ≤ cut b (i+1)
  | 0, hu => ⟨0,le_rfl,hl,hu⟩
  | n+1, hu =>
    (le_total z (cut b (n+1))).elim
      (fun h => let ⟨j,hj,lo',hi'⟩ := locate b z hl n h
                ⟨j,hj.trans (Nat.le_succ n),lo',hi'⟩)
      (fun h => ⟨n+1, le_rfl, h, hu⟩)

def inBox (b : Box) (r : ℝ) : Prop := (cut b 0:ℝ) ≤ grid*r ∧ grid*r ≤ cut b 16

theorem covered {b : Box} {r : ℝ} (h : inBox b r) :
    ∃ s, Nonempty (Table degree r (p' b s) (q' b s)) :=
  let ⟨i,hi,hl,hu⟩ := locate b _ h.1 15 h.2
  let ⟨_,_,hx,hy,hs,hr⟩ := barycentric hl hu
  ⟨⟨i,Nat.lt_succ_of_le hi⟩, ⟨segmentTable b ⟨i,Nat.lt_succ_of_le hi⟩ hx hy hs hr⟩⟩

/-- A concrete verification on all 153 pairs, integer floors, all factor
entries, and the real chord bounds. No stationarity hypothesis is needed. -/
theorem whole_chord {X : Configuration} (hx : Admissible X)
    (hd : ∀ i j, i < j → inBox (box i j) ‖X i-X j‖) : U < energy X :=
  let seg := fun i j => if h : i < j then Classical.choose (covered (hd i j h)) else 0
  let tab (i j : Label) (h : i < j) :
      Table degree ‖X i-X j‖ (p' (box i j) (seg i j)) (q' (box i j) (seg i j)) := by
    simpa only [seg, dif_pos h] using Classical.choice (Classical.choose_spec (covered (hd i j h)))
  V05 degree F m (fun i j => p' (box i j) (seg i j)) (fun i j => q' (box i j) (seg i j))
    hx tab (fun i j h k => row_checked i j h (row (seg i j) k)) accepted

