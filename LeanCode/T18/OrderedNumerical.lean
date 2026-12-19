import T18.OrderedBase
import T18.TreeOrdered
import T18.OrderedColumns
import T18.GlobalV05

/-! The arithmetic obligations for a degree-six leaf. The predicate
Numeric uses only integer factor, score and row inequalities. -/
namespace Thomson18.Ordered.D6
noncomputable section
open Finset Matrix Zonal

abbrev Degree := Fin 6
abbrev Factors := Degree → Matrix (Fin 9) Label ℤ
abbrev Grid := Tree.Pair → Nat → ℤ
def degree (i : Degree) : Nat := i.val + 1

def Rows (a b : ℤ) (p : J → Degree → ℤ) (q : J → ℤ) : Prop :=
  ∀ j : J, 0 < den a b j ∧ q j * den a b j ≤ 2^26 * num a b 0 j ∧
    ∀ i : Degree, p j i * den a b j ≤ 2^26 * num a b (i.val+1) j ∧
      2^26 * num a b (i.val+1) j ≤ (p j i + 1) * den a b j

def Segment (a b : ℤ) (z : Degree → ℤ) (m : ℤ) : Prop :=
  ∃ (p : J → Degree → ℤ) (q : J → ℤ), Rows a b p q ∧ ∀ j, m ≤ score z (p j) (q j)

def Cell (g : Nat → ℤ) (bounds : Nat × Nat) (z : Degree → ℤ) (m : ℤ) : Prop :=
  bounds.1 < bounds.2 ∧ bounds.2 ≤ 32 ∧
    ∀ s, bounds.1 ≤ s → s < bounds.2 → Segment (g s) (g (s+1)) z m

def gram (F : Factors) (i j : Label) (k : Degree) := ((F k)ᵀ * F k) i j

def Numeric (g : Grid) (b : Tree.Box) : Prop :=
  ∃ (F : Factors) (m : Label → Label → ℤ), accept (total F m) ∧
    ∀ i j, i < j → Cell (g (pos i j)) (b (pos i j).val) (gram F i j) (m i j)

theorem common_pos : (0:ℝ) < common := by norm_num [common, D]

theorem combine {x y r : ℝ} (f : Column) (h : ev x y f = common*r) :
    (∑ j : J, (wt x y j / common) * (f j:ℝ)) = r :=
  calc
    _ = ev x y f / common := by simp only [ev, sum_div, div_mul_eq_mul_div]
    _ = _ := by rw [h, mul_div_cancel_left₀ _ common_pos.ne']

def segmentTable {a b : ℤ} {p : J → Degree → ℤ} {q : J → ℤ} (h : Rows a b p q)
    {r x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y = 1) (hr : a*x + b*y = D*r) :
    Table degree r p q where
  w j := wt x y j / common
  d j := den a b j
  b j := num a b 0 j
  c j i := num a b (i.val+1) j
  w_nonneg j := div_nonneg (mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)) common_pos.le
  d_pos j := by exact_mod_cast (h j).1
  den := combine _ (ev_den hs hr)
  base := combine _ ((ev_base hs a b).trans (mul_one _).symm)
  num i := combine _ (ev_num hs hr i)
  base_lo j := by exact_mod_cast (h j).2.1
  lo j i := by exact_mod_cast ((h j).2.2 i).1
  hi j i := by exact_mod_cast ((h j).2.2 i).2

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

theorem locate (f : Nat → ℤ) (r : ℝ) (l : ℕ) (hl : (f l : ℝ) ≤ r) :
    ∀ {u : ℕ}, l < u → r ≤ f u → ∃ j, l ≤ j ∧ j < u ∧ (f j : ℝ) ≤ r ∧ r ≤ f (j+1)
  | 0, h, _ => False.elim (Nat.not_lt_zero _ h)
  | k+1, h, hu =>
    if e : l = k then ⟨k, e.le, Nat.lt_succ_self _, e ▸ hl, hu⟩
    else
      (le_total r (f k)).elim (fun hk =>
        let ⟨j,hj,hjk,ha,hb⟩ := locate f r l hl (lt_of_le_of_ne (Nat.le_of_lt_succ h) e) hk
        ⟨j,hj,Nat.lt_succ_of_lt hjk,ha,hb⟩)
        (fun hk => ⟨k,Nat.le_of_lt_succ h,Nat.lt_succ_self _,hk,hu⟩)

def HasTable (z : Degree → ℤ) (m : ℤ) (r : ℝ) :=
  ∃ (p : J → Degree → ℤ) (q : J → ℤ),
    Nonempty (Table degree r p q) ∧ ∀ j, m ≤ score z (p j) (q j)

theorem cell_table {f : Nat → ℤ} {l : Nat × Nat} {z : Degree → ℤ} {m : ℤ} {r : ℝ}
    (h : Cell f l z m)
    (hr : ((f l.1 : ℝ) / 32000000000) ≤ r ∧ r ≤ ((f l.2 : ℝ) / 32000000000)) :
    HasTable z m r :=
  have hl : (f l.1 : ℝ) ≤ D * r := by norm_num [D] at *; linarith only [hr.1]
  have hu : D * r ≤ (f l.2 : ℝ) := by norm_num [D] at *; linarith only [hr.2]
  let ⟨s,hs,ht,ha,hb⟩ := locate f (D * r) l.1 hl h.1 hu
  let ⟨p,q,rows,hc⟩ := h.2.2 s hs ht
  let ⟨_,_,hx,hy,he,ht'⟩ := barycentric ha hb
  ⟨p,q,⟨segmentTable rows hx hy he ht'⟩,hc⟩

def realGrid (g : Grid) : Tree.Grid := fun i k => (g i k : ℝ) / 32000000000

theorem numerical_sound {g : Grid} {b : Tree.Box} (h : Numeric g b)
    {Y : Configuration} (hy : Admissible Y) (hc : Tree.Contains (realGrid g) (Tree.chord Y) b) :
    U < energy Y :=
  let ⟨F,m,ha,hv⟩ := h
  have ht : ∀ i j, i < j → HasTable (gram F i j) (m i j) ‖Y i-Y j‖ :=
    fun i j hij =>
      have hr : Tree.chord Y (pos i j) = ‖Y i-Y j‖ :=
        by simp only [Tree.chord, pos_spec i j hij]
      hr ▸ cell_table (hv i j hij) (hc (pos i j))
  let p := fun i j => if e : i < j then Classical.choose (ht i j e) else 0
  let q := fun i j => if e : i < j then Classical.choose (Classical.choose_spec (ht i j e)) else 0
  have hs : ∀ i j, i < j → Nonempty (Table degree ‖Y i-Y j‖ (p i j) (q i j)) ∧
      ∀ k, m i j ≤ score (gram F i j) (p i j k) (q i j k) :=
    fun i j hij => by
      simpa only [p, q, dif_pos hij] using Classical.choose_spec (Classical.choose_spec (ht i j hij))
  V05 degree F m p q hy (fun i j e => Classical.choice (hs i j e).1)
    (fun i j e => (hs i j e).2) ha

end
end Thomson18.Ordered.D6

