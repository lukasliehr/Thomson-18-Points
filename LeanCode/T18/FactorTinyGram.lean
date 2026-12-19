import T18.FactorTinyKernel
import T18.FactorGram

/-! Each input field is two bits. Taking their sum gives a biased trit in
{0,1,2}, so arbitrary inputs are safe. After subtracting one this lies
in {-1,0,1}. One packed product implements an 18 by 18 outer product. -/
noncomputable section
namespace Thomson18.Tiny
open CAP Finset
open FactorFast (addUp)
open FactorReplay (force addUp_eq repeat_eq mask_rep)
set_option exponentiation.threshold 10000
set_option Elab.async false

def digit (x j : ℕ) : ℕ :=
  slot 10 x j % 2 + slot 10 (x >>> 1) j % 2

theorem digit_bound (x j : ℕ) : digit x j ≤ 2 := by unfold digit; omega

theorem dense_rep (n r : ℕ) :
    dense n r = packSum 10 18 (digit (slot 180 n r)) :=
  let x := slot 180 n r
  let lo := mask_rep 10 18 1 x (by decide) (slot_lt _ _ _)
  let hi := mask_rep 10 18 1 (x >>> 1) (by decide)
    (by rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_self _ _).trans_lt (slot_lt _ _ _))
  by unfold digit
     rw [packSum_add]
     simpa only [dense,x,Nat.add_eq,Nat.land_eq,Nat.shiftRight_eq',show mask 1 = 1 by decide,one_mul,pow_one] using congrArg₂ (· + ·) lo hi

theorem dense_lt (n r : ℕ) : dense n r < 2^180 :=
  (dense_rep n r).trans_lt (packSum_lt _ _ _ (fun j _ => (digit_bound _ j).trans_lt (by decide)))

theorem dense_bound (n r j : ℕ) (hj : j < 18) : slot 10 (dense n r) j ≤ 2 := by
  rw [dense_rep,slot_packSum 10 18 _ (fun k _ => (digit_bound _ k).trans_lt (by decide)) j hj]
  exact digit_bound _ _

theorem shift_row (x j : ℕ) (hj : j < 18) :
    slot 10 (slot 180 x j) j = slot 10 x (19*j) := by
  rw [slot_eq 180, slot_mod 10 _ 18 j hj, show 180*j = 10*(18*j) by omega,
    slot_div 10 _ (18*j) j, show 18*j+j = 19*j by omega]

theorem low_word (x j : ℕ) : slot 190 x j % 2^10 = slot 10 x (19*j) := by
  rw [slot_eq, slot_eq, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 10 ≤ 190))]
  rw [show 190*j = 10*(19*j) by omega]

theorem sparse_eq (x : ℕ) (hx : x < 2^180) :
    sparse x = packSum 190 18 (slot 10 x) :=
  let y := x * ones 180 18
  let hy : y = packSum 180 18 (fun _ => x) := repeat_eq (by decide) _ _
  let hlt : y < 2^(190*18) :=
    lt_of_lt_of_le ((hy.trans_lt (packSum_lt _ _ _ (fun _ _ => hx))))
      (Nat.pow_le_pow_right (by decide) (by decide))
  (mask_rep 190 18 10 y (by decide) hlt).trans
    (packSum_congr _ _ fun j hj =>
      (low_word y j).trans ((shift_row y j hj).symm.trans
        (by rw [hy, slot_packSum 180 18 _ (fun _ _ => hx) j hj])))


def mat (f : ℕ → ℕ → ℕ) :=
  packSum 190 18 (fun j => packSum 10 18 (fun i => f i j))

variable {f g : ℕ → ℕ → ℕ}

theorem mat_add (f g : ℕ → ℕ → ℕ) :
    mat (fun i j => f i j + g i j) = mat f + mat g := by
  simp only [mat, packSum_add]

theorem mat_mul (a : ℕ) (f : ℕ → ℕ → ℕ) :
    mat (fun i j => a * f i j) = a * mat f := by
  simp only [mat, packSum_mul]

theorem mat_congr (h : ∀ i j, i < 18 → j < 18 → f i j = g i j) :
    mat f = mat g :=
  packSum_congr _ _ (fun j hj => packSum_congr _ _ fun i hi => h i j hi hj)

theorem mat_sub (h : ∀ i j, i < 18 → j < 18 → g i j ≤ f i j) :
    mat f - mat g = mat (fun i j => f i j - g i j) :=
  Nat.sub_eq_of_eq_add
    ((mat_congr fun i j hi hj => (Nat.sub_add_cancel (h i j hi hj)).symm).trans
      (mat_add _ g))

theorem mat_outer (x y : ℕ → ℕ) :
    mat (fun i j => x i * y j) = packSum 10 18 x * packSum 190 18 y := by
  simp only [mat, packSum, sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mat_one : mat (fun _ _ => 1) = gridOnes := by
  simpa only [one_mul, ones_eq 10 18 (by decide), ones_eq 190 18 (by decide)]
    using (mat_outer (fun _ => 1) (fun _ => 1)).trans (show _ = gridOnes by rw [gridOnes, ones_eq 10 18 (by decide), ones_eq 190 18 (by decide)]; rfl)


def entry (x y : ℕ) := x*y+2-(x+y)

theorem uncompensated {x y : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) : x+y ≤ x*y+2 := by
  interval_cases x <;> interval_cases y <;> decide

theorem entry_bound {x y : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) : entry x y ≤ 2 := by
  interval_cases x <;> interval_cases y <;> decide

theorem entry_cast {x y : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) :
    (entry x y:ℤ) = ((x:ℤ)-1)*((y:ℤ)-1)+1 := by
  simp only [entry, Nat.cast_sub (uncompensated hx hy), Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

def row (n r : ℕ) := slot 10 (dense n r)

theorem row_rep (n r : ℕ) : packSum 10 18 (row n r) = dense n r :=
  packSum_slot _ _ _ (dense_lt n r)

theorem product_eq (n r : ℕ) :
    product (dense n r) (sparse (dense n r)) =
      mat (fun i j => entry (row n r i) (row n r j)) :=
  let x := row n r
  let y := dense n r
  let z := sparse y
  let h1 : mat (fun i j => x i * x j) = y * z :=
    (mat_outer x x).trans (congrArg₂ (· * ·) (row_rep n r) (sparse_eq y (dense_lt n r)).symm)
  let h2 : mat (fun i _ => x i) = y * ones 190 18 :=
    by simpa only [mul_one, row_rep n r, ones_eq 190 18 (by decide), x, y]
      using mat_outer (row n r) (fun _ => 1)
  let h3 : mat (fun _ j => x j) = ones 10 18 * z :=
    by simpa only [one_mul, ones_eq 10 18 (by decide)] using
      (mat_outer (fun _ => 1) x).trans
        (congrArg (fun q => packSum 10 18 (fun _ => 1) * q) (sparse_eq y (dense_lt n r)).symm)
  let h4 : mat (fun _ _ => 2) = 2 * gridOnes :=
    by simpa only [mul_one] using
      (mat_mul 2 (fun _ _ => 1)).trans (congrArg (2 * ·) mat_one)
  let hs := mat_sub (f := fun i j => x i * x j + 2)
    (g := fun i j => x i + x j)
    (fun i j hi hj => uncompensated (dense_bound n r i hi) (dense_bound n r j hj))
  by
    rw [mat_add, mat_add, h1, h2, h3, h4] at hs
    exact hs


theorem mat_const (a : ℕ) : mat (fun _ _ => a) = a * gridOnes := by
  simpa only [mul_one] using (mat_mul a (fun _ _ => 1)).trans (congrArg (a * ·) mat_one)

theorem mat_sum (r : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    mat (fun i j => ∑ k ∈ range r, f k i j) = ∑ k ∈ range r, mat (f k) := by
  simp only [mat, packSum_sum]

theorem slot_row (x i j : ℕ) (hi : i < 18) :
    slot 10 (slot 190 x j) i = slot 10 x (i + 19*j) := by
  rw [slot_eq 190, slot_mod 10 _ 19 i (by omega), show 190*j = 10*(19*j) by omega,
    slot_div 10 _ (19*j) i, Nat.add_comm (19*j) i]

theorem slot_mat (h : ∀ i j, i < 18 → j < 18 → f i j < 2^10)
    (i j : ℕ) (hi : i < 18) (hj : j < 18) : slot 10 (mat f) (i + 19*j) = f i j :=
  let hrow : ∀ j, j < 18 → (packSum 10 18 fun i => f i j) < 2^190 := fun j hj =>
    (packSum_lt _ _ _ fun i hi => h i j hi hj).trans_le
      (Nat.pow_le_pow_right (by decide) (by decide))
  by rw [← slot_row _ i j hi, mat, slot_packSum 190 18 _ hrow j hj,
    slot_packSum 10 18 _ (fun i hi => h i j hi hj) i hi]


def field (n r i j : ℕ) := ∑ k ∈ range r, entry (row n k i) (row n k j)

theorem gram_eq (n r : ℕ) : gram n r = mat (field n r) :=
  let h := fun k i j => entry (row n k i) (row n k j)
  let f := fun k => frcN (dense n k) (fun x => product x (sparse x))
  let he : ∀ k, f k = mat (h k) := fun k =>
    (force (dense n k) (fun x => product x (sparse x))).trans (product_eq n k)
  (addUp_eq r f).trans ((sum_congr rfl fun k _ => he k).trans (mat_sum r h).symm)

theorem field_le (n r i j : ℕ) (hi : i < 18) (hj : j < 18) : field n r i j ≤ r*2 :=
  calc
    _ ≤ ∑ _ ∈ range r, (2:ℕ) := sum_le_sum fun k _ =>
      entry_bound (dense_bound n k i hi) (dense_bound n k j hj)
    _ = _ := by simp

def F (n r : ℕ) : Matrix (Fin r) Label ℤ := fun k i => (row n k i : ℤ)-1

def dot (n r : ℕ) (i j : Label) : ℤ := ((F n r).transpose * F n r) i j

theorem field_cast (n r : ℕ) (i j : Label) :
    (field n r i j : ℤ) = dot n r i j + r := by
  have e (k : ℕ) : (entry (row n k i) (row n k j) : ℤ) =
      ((row n k i:ℤ)-1)*((row n k j:ℤ)-1)+1 :=
    entry_cast (dense_bound n _ _ i.isLt) (dense_bound n _ _ j.isLt)
  simp only [field,Nat.cast_sum,e,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    mul_one,dot,Matrix.mul_apply,Matrix.transpose_apply,F]
  rw [← Fin.sum_univ_eq_sum_range]


theorem mux (n m : ℕ) (i j : Label) :
    slot 10 (gram n 18 * 19 + gram m 9) (i.val+19*j.val) =
      19*field n 18 i j + field m 9 i j :=
  let f := fun u v => 19 * field n 18 u v + field m 9 u v
  let e : mat f = gram n 18 * 19 + gram m 9 := by
    unfold f
    rw [mat_add, mat_mul, ← gram_eq, ← gram_eq,mul_comm]
  let hu : ∀ u v, u < 18 → v < 18 → f u v < 2^10 :=
    fun u v hi hj =>
      let p := field_le n 18 u v hi hj
      let q := field_le m 9 u v hi hj
      by unfold f; omega
  by rw [← e]; exact slot_mat hu i j i.isLt j.isLt

theorem diag (n r : ℕ) (hr : r ≤ 18) (i : Label) :
    (slot 10 (gram n r) (Nat.mul 20 i.val) : ℤ) = dot n r i i + r := by
  have hi : Nat.mul 20 i.val = i.val + 19*i.val := by rw [Nat.mul_eq]; omega
  have hu : ∀ u v, u < 18 → v < 18 → field n r u v < 2^10 :=
    fun u v hj hk => (field_le n r u v hj hk).trans_lt (by omega)
  rw [hi,gram_eq,slot_mat hu i i i.isLt i.isLt, field_cast]

theorem trace_cast (n r : ℕ) (hr : r ≤ 18) :
    (trace (gram n r):ℤ) = (∑ i, dot n r i i) + 18*r := by
  rw [trace,addUp_eq,← Fin.sum_univ_eq_sum_range]
  simp only [Nat.cast_sum,diag n r hr,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]

end Thomson18.Tiny
