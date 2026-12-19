import T18.Basic

noncomputable section
open scoped BigOperators RealInnerProductSpace

namespace Thomson18.Geometry

/-- A simultaneous size and absolute approximation bound, in integer units. -/
structure Box (r e x : ℝ) (q : ℤ) : Prop where
  size : |x| ≤ r
  bound : |(q : ℝ)| ≤ r
  err : |x - (q : ℝ)| ≤ e

namespace Box

variable {r e s f x y : ℝ} {p q : ℤ}

theorem neg (h : Box r e x p) : Box r e (-x) (-p) :=
  ⟨by simpa using h.size, by simpa using h.bound, by rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]; exact h.err⟩

theorem add (h : Box r e x p) (k : Box s f y q) :
    Box (r+s) (e+f) (x+y) (p+q) :=
  ⟨(abs_add_le x y).trans (add_le_add h.size k.size),
   by simpa using (abs_add_le (p : ℝ) q).trans (add_le_add h.bound k.bound),
   calc
     |x + y - ↑(p+q)| = |(x - ↑p) + (y - ↑q)| := by rw [Int.cast_add, add_sub_add_comm]
     _ ≤ e + f := (abs_add_le _ _).trans (add_le_add h.err k.err)⟩

theorem mul (h : Box r e x p) (k : Box s f y q) :
    Box (r*s) (r*f + e*s) (x*y) (p*q) :=
  ⟨by simpa [abs_mul] using mul_le_mul h.size k.size (abs_nonneg _) ((abs_nonneg _).trans h.size),
   by simpa [abs_mul] using mul_le_mul h.bound k.bound (abs_nonneg _) ((abs_nonneg _).trans h.bound),
   calc
     |x * y - ↑(p*q)| = |x * (y - ↑q) + (x - ↑p) * ↑q| := by
       conv_rhs => rw [mul_sub, sub_mul, sub_add_sub_cancel]
       rw [Int.cast_mul]
     _ ≤ _ := (abs_add_le _ _).trans (add_le_add
       (by simpa [abs_mul] using mul_le_mul h.size k.err (abs_nonneg _) ((abs_nonneg _).trans h.size))
       (by simpa [abs_mul] using mul_le_mul h.err k.bound (abs_nonneg _) ((abs_nonneg _).trans h.err)))⟩

end Box

structure Grid where
  x : ℤ
  y : ℤ
  z : ℤ

def table : Label → Grid :=
  ![⟨0, 0, 1000000⟩,
    ⟨0, 0, -1000000⟩,
    ⟨737683, 0, 675147⟩,
    ⟨0, 737683, 675147⟩,
    ⟨-737683, 0, 675147⟩,
    ⟨0, -737683, 675147⟩,
    ⟨692324, 692324, 203410⟩,
    ⟨-692324, 692324, 203410⟩,
    ⟨-692324, -692324, 203410⟩,
    ⟨692324, -692324, 203410⟩,
    ⟨979094, 0, -203410⟩,
    ⟨0, 979094, -203410⟩,
    ⟨-979094, 0, -203410⟩,
    ⟨0, -979094, -203410⟩,
    ⟨521621, 521621, -675147⟩,
    ⟨-521621, 521621, -675147⟩,
    ⟨-521621, -521621, -675147⟩,
    ⟨521621, -521621, -675147⟩]

structure Cell (x : Point) (p : Grid) : Prop where
  fst : Box 1000000 1 (1000000 * x 0) p.x
  snd : Box 1000000 1 (1000000 * x 1) p.y
  thd : Box 1000000 1 (1000000 * x 2) p.z

theorem inner_xyz (x y : Point) :
    ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem unit_xyz (x : Point) (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) : ‖x‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, h]

theorem bound_heights {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) :
    0.67514716 ≤ a ∧ a ≤ 0.67514717 ∧ 0.20341042 ≤ b ∧ b ≤ 0.20341043 := by
  norm_num [StrictDigits] at ha hb ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩


theorem negCell {x : ℝ} {p : ℤ} (h : Box 1000000 1 (1000000 * x) p) :
    Box 1000000 1 (1000000 * -x) (-p) := by simpa only [mul_neg] using h.neg

theorem mkCell {x : ℝ} {p : ℤ} (hp : |(p : ℝ)| ≤ 999999)
    (lo : (p : ℝ) - 1 ≤ 1000000 * x) (hi : 1000000 * x ≤ (p : ℝ) + 1) :
    Box 1000000 1 (1000000 * x) p :=
  ⟨abs_le.mpr ⟨by linarith [(abs_le.mp hp).1], by linarith [(abs_le.mp hp).2]⟩,
    hp.trans (by norm_num), abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem sqrtCell {x : ℝ} {p : ℤ} (hp : |(p : ℝ)| ≤ 999999)
    (h : 1 ≤ (p : ℝ)) (lo : (((p : ℝ) - 1) / 1000000)^2 ≤ x)
    (hi : x ≤ (((p : ℝ) + 1) / 1000000)^2) :
    Box 1000000 1 (1000000 * Real.sqrt x) p :=
  have low := (Real.le_sqrt (by linarith : 0 ≤ ((p : ℝ)-1)/1000000)
    ((sq_nonneg _).trans lo)).mpr lo
  have high := Real.sqrt_le_iff.mpr ⟨(by linarith : 0 ≤ ((p : ℝ)+1)/1000000), hi⟩
  mkCell hp (by linarith) (by linarith)

set_option maxHeartbeats 1200000 in
theorem cells {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) (i : Label) :
    Cell (rings a b i) (table i) :=
  have ⟨al, au, bl, bu⟩ := bound_heights ha hb
  have asq := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 0.67514716) (by linarith : 0 ≤ a) |>.mpr al
  have asq' := sq_le_sq₀ (by linarith : 0 ≤ a) (by norm_num : (0 : ℝ) ≤ 0.67514717) |>.mpr au
  have bsq := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 0.20341042) (by linarith : 0 ≤ b) |>.mpr bl
  have bsq' := sq_le_sq₀ (by linarith : 0 ≤ b) (by norm_num : (0 : ℝ) ≤ 0.20341043) |>.mpr bu
  have h0 : Box 1000000 1 (1000000 * (0:ℝ)) 0 := by constructor <;> norm_num
  have h1 : Box 1000000 1 (1000000 * (1:ℝ)) 1000000 := by constructor <;> norm_num
  have he : Box 1000000 1 (1000000 * a) 675147 := mkCell (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hf : Box 1000000 1 (1000000 * b) 203410 := mkCell (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hu : Box 1000000 1 (1000000 * Real.sqrt (1-a^2)) 737683 :=
    sqrtCell (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hv : Box 1000000 1 (1000000 * Real.sqrt ((1-b^2)/2)) 692324 :=
    sqrtCell (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hw : Box 1000000 1 (1000000 * Real.sqrt (1-b^2)) 979094 :=
    sqrtCell (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hz : Box 1000000 1 (1000000 * Real.sqrt ((1-a^2)/2)) 521621 :=
    sqrtCell (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  by
    fin_cases i
    · exact ⟨h0, h0, h1⟩
    · exact ⟨h0, h0, negCell h1⟩
    · exact ⟨hu, h0, he⟩
    · exact ⟨h0, hu, he⟩
    · exact ⟨negCell hu, h0, he⟩
    · exact ⟨h0, negCell hu, he⟩
    · exact ⟨hv, hv, hf⟩
    · exact ⟨negCell hv, hv, hf⟩
    · exact ⟨negCell hv, negCell hv, hf⟩
    · exact ⟨hv, negCell hv, hf⟩
    · exact ⟨hw, h0, negCell hf⟩
    · exact ⟨h0, hw, negCell hf⟩
    · exact ⟨negCell hw, h0, negCell hf⟩
    · exact ⟨h0, negCell hw, negCell hf⟩
    · exact ⟨hz, hz, negCell he⟩
    · exact ⟨negCell hz, hz, negCell he⟩
    · exact ⟨negCell hz, negCell hz, negCell he⟩
    · exact ⟨hz, negCell hz, negCell he⟩


def approx (i j : Label) : ℤ :=
  (table i).x * (table j).x + (table i).y * (table j).y + (table i).z * (table j).z

theorem dot_bound {x : Configuration} (hc : ∀ i, Cell (x i) (table i)) (i j : Label) :
    |10^12 * ⟪x i,x j⟫ - (approx i j : ℝ)| ≤ 6000000 :=
  have u := hc i
  have v := hc j
  have h := (((u.fst.mul v.fst).add (u.snd.mul v.snd)).add (u.thd.mul v.thd)).err
  by
    rw [inner_xyz, approx]
    convert h using 1 <;> ring_nf

set_option maxHeartbeats 800000 in
theorem unit {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) (i : Label) :
    ‖rings a b i‖ = 1 :=
  have ⟨al, au, bl, bu⟩ := bound_heights ha hb
  have sa : 0 ≤ 1 - a^2 := by nlinarith
  have sb : 0 ≤ 1 - b^2 := by nlinarith
  have sa' : 0 ≤ (1 - a^2) / 2 := div_nonneg sa (by norm_num)
  have sb' : 0 ≤ (1 - b^2) / 2 := div_nonneg sb (by norm_num)
  unit_xyz _ (by
    fin_cases i
    · change (0)^2 + (0)^2 + (1)^2 = (1:ℝ)
      norm_num
    · change (0)^2 + (0)^2 + (-1)^2 = (1:ℝ)
      norm_num
    · change (Real.sqrt (1 - a^2))^2 + (0)^2 + (a)^2 = (1:ℝ)
      simp only [Real.sq_sqrt sa]
      ring
    · change (0)^2 + (Real.sqrt (1 - a^2))^2 + (a)^2 = (1:ℝ)
      simp only [Real.sq_sqrt sa]
      ring
    · change (-Real.sqrt (1 - a^2))^2 + (0)^2 + (a)^2 = (1:ℝ)
      simp only [neg_sq, Real.sq_sqrt sa]
      ring
    · change (0)^2 + (-Real.sqrt (1 - a^2))^2 + (a)^2 = (1:ℝ)
      simp only [neg_sq, Real.sq_sqrt sa]
      ring
    · change (Real.sqrt ((1 - b^2)/2))^2 + (Real.sqrt ((1 - b^2)/2))^2 + (b)^2 = (1:ℝ)
      simp only [Real.sq_sqrt sb']
      ring
    · change (-Real.sqrt ((1 - b^2)/2))^2 + (Real.sqrt ((1 - b^2)/2))^2 + (b)^2 = (1:ℝ)
      simp only [neg_sq, Real.sq_sqrt sb']
      ring
    · change (-Real.sqrt ((1 - b^2)/2))^2 + (-Real.sqrt ((1 - b^2)/2))^2 + (b)^2 = (1:ℝ)
      simp only [neg_sq, Real.sq_sqrt sb']
      ring
    · change (Real.sqrt ((1 - b^2)/2))^2 + (-Real.sqrt ((1 - b^2)/2))^2 + (b)^2 = (1:ℝ)
      simp only [neg_sq, Real.sq_sqrt sb']
      ring
    · change (Real.sqrt (1 - b^2))^2 + (0)^2 + (-b)^2 = (1:ℝ)
      simp only [neg_sq, Real.sq_sqrt sb]
      ring
    · change (0)^2 + (Real.sqrt (1 - b^2))^2 + (-b)^2 = (1:ℝ)
      simp only [neg_sq, Real.sq_sqrt sb]
      ring
    · change (-Real.sqrt (1 - b^2))^2 + (0)^2 + (-b)^2 = (1:ℝ)
      simp only [neg_sq, Real.sq_sqrt sb]
      ring
    · change (0)^2 + (-Real.sqrt (1 - b^2))^2 + (-b)^2 = (1:ℝ)
      simp only [neg_sq, Real.sq_sqrt sb]
      ring
    · change (Real.sqrt ((1 - a^2)/2))^2 + (Real.sqrt ((1 - a^2)/2))^2 + (-a)^2 = (1:ℝ)
      simp only [neg_sq, Real.sq_sqrt sa']
      ring
    · change (-Real.sqrt ((1 - a^2)/2))^2 + (Real.sqrt ((1 - a^2)/2))^2 + (-a)^2 = (1:ℝ)
      simp only [neg_sq, Real.sq_sqrt sa']
      ring
    · change (-Real.sqrt ((1 - a^2)/2))^2 + (-Real.sqrt ((1 - a^2)/2))^2 + (-a)^2 = (1:ℝ)
      simp only [neg_sq, Real.sq_sqrt sa']
      ring
    · change (Real.sqrt ((1 - a^2)/2))^2 + (-Real.sqrt ((1 - a^2)/2))^2 + (-a)^2 = (1:ℝ)
      simp only [neg_sq, Real.sq_sqrt sa']
      ring)

def edge (i j : Label) : Bool := decide (i ≠ j ∧ 400000000000 < approx i j)

set_option maxHeartbeats 3000000 in
theorem check_adj : ∀ i j : Label, i ≠ j →
    (edge i j = true → 455806000000 < approx i j ∧ approx i j < 675194000000) ∧
    (edge i j = false → approx i j < 203494000000) := by decide +kernel

theorem pair_bounds {x : Configuration} (hc : ∀ i, Cell (x i) (table i))
    (i j : Label) (hne : i ≠ j) :
    (edge i j = true → 0.4558 < ⟪x i,x j⟫ ∧ ⟪x i,x j⟫ < 0.6752) ∧
    (edge i j = false → ⟪x i,x j⟫ < 0.2035) :=
  have hg := (abs_le.mp (dot_bound hc i j))
  have hn := check_adj i j hne
  ⟨fun e =>
    have h1 : (455806000000 : ℝ) < approx i j := by exact_mod_cast (hn.1 e).1
    have h2 : (approx i j : ℝ) < 675194000000 := by exact_mod_cast (hn.1 e).2
    ⟨by linarith, by linarith⟩,
   fun e =>
    have h1 : (approx i j : ℝ) < 203494000000 := by exact_mod_cast hn.2 e
    by linarith⟩

theorem right_bound {x : Configuration} (hc : ∀ i, Cell (x i) (table i))
    (i j : Label) (hne : i ≠ j) : ⟪x i,x j⟫ < 0.6752 :=
  have h := pair_bounds hc i j hne
  (Bool.eq_false_or_eq_true (edge i j)).elim
    (fun t => (h.1 t).2)
    (fun t => (h.2 t).trans (by norm_num))

end Thomson18.Geometry

namespace Thomson18

open _root_.Thomson18.Geometry

theorem rings_admissible {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) :
    Admissible (rings a b) :=
  ⟨fun i j he => Classical.byContradiction fun hne =>
    have h := right_bound (cells ha hb) i j hne
    by
      rw [he, real_inner_self_eq_norm_sq, unit ha hb] at h
      norm_num at h, unit ha hb⟩

end Thomson18


