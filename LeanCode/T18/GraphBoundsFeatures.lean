import T18.GraphBoundsRaw
import T18.LabelledRoot
import CAP.Wsos.Cheb

/-! Directed pair polynomials, the packed root factors, and positivity
of all 22 rooted blocks. Root slots at coinciding labels are zero. -/
noncomputable section
namespace Thomson18.Crossing.Price
open scoped RealInnerProductSpace
open CAP.Wsos CAP.ThreePoint Finset


def lo : Kind → ℝ
  | .side => 0.390
  | .diagonal => 0.35
  | _ => -1

def hi : Kind → ℝ
  | .diagonal => 0.641
  | _ => 0.744

def interval (p : Kind) := Set.Icc (lo p) (hi p)

def scale (p : Kind) (u : ℝ) := (2*u-hi p-lo p)/(hi p-lo p)

theorem inside {p : Kind} {u : ℝ} (h : u ∈ interval p) : |scale p u| ≤ 1 :=
  have hp : 0 < hi p-lo p := by cases p <;> norm_num [lo,hi]
  abs_le.mpr ⟨(le_div_iff₀ hp).mpr (by linarith only [h.1]), (div_le_iff₀ hp).mpr
    (by linarith only [h.2])⟩

def poly (w : List ℤ) (x : ℝ) :=
  ∑ n ∈ range w.length, ((w[n]?.getD 0 : ℤ) : ℝ)/2^48 * tV x n

def mag (w : List ℤ) := ∑ n ∈ range w.length, |((w[n]?.getD 0 : ℤ) : ℝ)/2^48|

theorem poly_abs (w : List ℤ) {x : ℝ} (h : |x| ≤ 1) : |poly w x| ≤ mag w :=
  (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun n _ => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_tV_le h n)

def actor (a : Bool) (p : Kind) (t : ℝ) : ℝ := poly (forces p a) (scale p t)

def action (Y : Configuration) (i j : Label) := actor (marked i) (kind i j) ⟪Y i,Y j⟫

def radial (p : Kind) (t : ℝ) := poly (ah p) (scale p t) - (aep p : ℝ)/2^48
def cube (p : Kind) (t : ℝ) := poly (aq p) (scale p t)
def err (p : Kind) := (aer p : ℝ)/2^48

def slotVal (a : Bool) (k : Fin 11) (p : Kind) (t : ℝ) (j : Fin 13) : ℝ :=
  if k.val + j.val < 11 then tV t j.val
  else if k.val ≤ 5 ∧
      ((k.val + j.val = 11 ∧ p = (if a then .side else .inter)) ∨
       (a = true ∧ k.val + j.val = 12 ∧ p = .diagonal)) then
    if k.val = 0 then scale p t else 1
  else 0

def factor (a : Bool) (k : Fin 11) : Matrix (Fin 13) (Fin 13) ℤ :=
  fun i j => entry (if a then rootA k.val else rootB k.val) (13*i.val + j.val)

def row (i j : Label) (k : Fin 11) (t : ℝ) (b : Fin 13) :=
  if i = j then (0:ℝ) else slotVal (marked i) k (kind i j) t b

def term (i j h : Label) (k : Fin 11) (u v w : ℝ) :=
  (∑ b, ∑ a, row i j k u a * Labelled.gram (factor (marked i) k) 48 a b * row i h k v b) *
    Zonal.Q k.val u v w

def kernel (i j h : Label) (u v w : ℝ) := ∑ k, term i j h k u v w

def roots (Y : Configuration) (i j h : Label) :=
  kernel i j h ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫

theorem positive_term {Y : Configuration} (ha : Admissible Y) (i : Label) (k : Fin 11) :
    0 ≤ ∑ j, ∑ h, term i j h k ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ :=
  let M : Matrix Label (Fin 13) ℝ := fun j b => row i j k ⟪Y i,Y j⟫ b
  have hp := (Labelled.gram_psd (factor (marked i) k) 48).mul_mul_conjTranspose_same M
  have he (j h : Label) :
      (M * Labelled.gram (factor (marked i) k) 48 * M.conjTranspose) j h *
        Zonal.Q k.val ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ =
        term i j h k ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ := by
    rw [Matrix.mul_apply,term]
    exact congrArg (· * _) (sum_congr rfl fun b _ => by
      rw [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,sum_mul])
  by simpa only [he] using Labelled.at_root ha i hp k.val

theorem roots_nonneg {Y : Configuration} (ha : Admissible Y) (i : Label) :
    0 ≤ ∑ j, ∑ h, roots Y i j h :=
  calc
    0 ≤ ∑ k, ∑ j, ∑ h, term i j h k ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ :=
      sum_nonneg fun k _ => positive_term ha i k
    _ = ∑ j, ∑ k, ∑ h, term i j h k ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem roots_coin (Y : Configuration) (i j : Label) :
    roots Y i i j = 0 ∧ roots Y i j i = 0 := by
  simp [roots,kernel,term,row]

theorem roots_diag {Y : Configuration} (ha : Admissible Y) (i j : Label) :
    roots Y i j j = kernel i j j ⟪Y i,Y j⟫ ⟪Y i,Y j⟫ 1 := by simp [roots,ha.2]

end Thomson18.Crossing.Price

