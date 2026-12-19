import T18.GlobalWholeGrid

/-! Construction of the full Bernstein table at degrees five and six.
Every floor is calculated by Euclidean division in the integers.
-/
noncomputable section
namespace Thomson18.Whole.Factor
open Zonal

abbrev Index (d : ℕ) := Fin (2*d+2)

def degree {d : ℕ} (i : Fin d) : ℕ := i.val+1

def divisor (d : ℕ) (a b : ℤ) (j : Index d) : ℤ :=
  if d = 5 then Basis.den a b j else Ordered.D6.den a b j

def column (d : ℕ) (a b : ℤ) (j : Index d) (k : ℕ) : ℤ :=
  if d = 5 then Basis.num a b k j else Ordered.D6.num a b k j

def ratio (d : ℕ) (a b : ℤ) (j : Index d) (k : ℕ) : ℤ :=
  (2^26 * column d a b j k) / divisor d a b j

def constant (d : ℕ) (a b : ℤ) (j : Index d) := ratio d a b j 0
def prices (d : ℕ) (a b : ℤ) (j : Index d) (i : Fin d) := ratio d a b j (i.val+1)

theorem positive5 {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (j : Basis.J) :
    0 < Basis.den a b j := by
  fin_cases j <;> simp [Basis.den, Basis.mix, Basis.grid, Basis.mon1] <;> positivity

theorem positive6 {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (j : Ordered.D6.J) :
    0 < Ordered.D6.den a b j := by
  fin_cases j <;> simp [Ordered.D6.den, Ordered.D6.mix, Ordered.D6.D, Ordered.D6.mon1] <;>
    positivity

def table5 {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    {r x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y = 1)
    (hr : a*x+b*y = Basis.grid*r) :
    Table degree r (prices 5 a b) (constant 5 a b) where
  w j := Basis.wt x y j / Basis.common
  d j := Basis.den a b j
  c j i := Basis.num a b (i.val+1) j
  b j := Basis.num a b 0 j
  w_nonneg j := div_nonneg (mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _))
    Lanes.First.common_pos.le
  d_pos j := by exact_mod_cast positive5 ha hb j
  den := Lanes.First.combine _ (Basis.ev_den hs hr)
  base := Lanes.First.combine _ ((Basis.ev_base hs a b).trans (mul_one _).symm)
  num i := Lanes.First.combine _ (Basis.ev_num hs hr i)
  base_lo j := by
    exact_mod_cast (show constant 5 a b j * Basis.den a b j ≤ 2^26 * Basis.num a b 0 j from
      Int.ediv_mul_le _ (positive5 ha hb j).ne')
  lo j i := by
    exact_mod_cast (show prices 5 a b j i * Basis.den a b j ≤ 2^26 * Basis.num a b (i.val+1) j from
      Int.ediv_mul_le _ (positive5 ha hb j).ne')
  hi j i := by
    exact_mod_cast (show 2^26 * Basis.num a b (i.val+1) j ≤
        (prices 5 a b j i + 1)*Basis.den a b j from
      (Int.lt_ediv_add_one_mul_self _ (positive5 ha hb j)).le)

theorem rows6 {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    Ordered.D6.Rows a b (prices 6 a b) (constant 6 a b) :=
  fun j =>
    let hd := positive6 ha hb j
    ⟨hd, Int.ediv_mul_le _ hd.ne',
     fun _ => ⟨Int.ediv_mul_le _ hd.ne', (Int.lt_ediv_add_one_mul_self _ hd).le⟩⟩

theorem make_table {d : ℕ} (hd : d = 5 ∨ d = 6) {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    {r x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y = 1) (hr : a*x+b*y = unit d*r) :
    Nonempty (Table degree r (prices d a b) (constant d a b)) := by
  rcases hd with rfl | rfl
  · exact ⟨table5 ha hb hx hy hs hr⟩
  · exact ⟨Ordered.D6.segmentTable (rows6 ha hb) hx hy hs hr⟩

end Thomson18.Whole.Factor

