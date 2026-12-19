import T18.GraphBoundsPoleRaw
noncomputable section
namespace Thomson18.Crossing.Star
open Finset CAP.Wsos CAP.ThreePoint
open scoped RealInnerProductSpace

open Labelled

def target (d : Bool) := if d then DrawingCounts.pole7 else DrawingCounts.pole3
def C (d : Bool) (i j k : Label) := (cost d (typ d i j k) : ℝ)/2^48

def scaled (d : Bool) := Price.tally fun i => Price.tally fun j => Price.tally fun k =>
  if Distinct3 i j k then cost d (typ d i j k) else 0

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem scaled_check : ∀ d : Bool,
    scaled d = 6 * (if d then DrawingCounts.p7 else DrawingCounts.p3) := by decide +kernel

theorem total (d : Bool) : dsum3 (C d) / 6 = target d :=
  have he : dsum3 (C d) = (scaled d : ℝ)/2^48 := by
    simp only [scaled,Price.tally_eq,dsum3,sum3,C,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_zero,sum_div,ite_div,zero_div]
  by rw [he,scaled_check]; cases d <;> simp only [target,DrawingCounts.pole3,DrawingCounts.pole7,
    Bool.false_eq_true,ite_false,ite_true,Nat.cast_mul,Nat.cast_ofNat] <;> ring

def zmat (d : Bool) (l : Fin 16) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => Price.entry (zones d l) (3*i.val+j.val)

def zBase (d : Bool) (i j : Fin 3) (t : ℝ) :=
  ∑ l, Labelled.gram (zmat d l) 48 i j * Zonal.P (l.val+1) t

def z (d : Bool) (i j : Fin 3) (t : ℝ) :=
  zBase d i j t + (zBase d i i 1 + zBase d j j 1) / 34

def zg (d : Bool) (Y : Configuration) (i j : Label) :=
  zBase d (site d i) (site d j) ⟪Y i,Y j⟫

def shifted (d : Bool) (Y : Configuration) (i j : Label) :=
  if i = j then 0 else z d (site d i) (site d j) ⟪Y i,Y j⟫ / 2

theorem gram_nonneg (d : Bool) {Y : Configuration} (ha : Admissible Y) :
    0 ≤ ∑ i, ∑ j, zg d Y i j :=
  calc
    0 ≤ ∑ l : Fin 16, ∑ i, ∑ j, Labelled.gram (zmat d l) 48 (site d i) (site d j) *
        Zonal.P (l.val+1) ⟪Y i,Y j⟫ :=
      sum_nonneg fun l _ => Zonal.projection ((gram_psd (zmat d l) 48).submatrix (site d)) ha.2 _
    _ = ∑ i, ∑ l : Fin 16, ∑ j, Labelled.gram (zmat d l) 48 (site d i) (site d j) *
        Zonal.P (l.val+1) ⟪Y i,Y j⟫ := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem z_symm (d : Bool) (i j : Fin 3) (t : ℝ) : z d i j t = z d j i t := by
  simp only [z,zBase,Labelled.gram_entry,mul_comm,add_comm]

private theorem spread (F : Labelled.Pair) :
    ∑ i, ∑ j, (if i ≠ j then (F i i + F j j)/34 else 0) = Labelled.trace F :=
  let g := fun i j => if i ≠ j then F i i else 0
  have h (i : Label) : (∑ j, g i j) = 17*F i i := by
    simp only [g,← sum_filter,sum_const,nsmul_eq_mul]
    rw [show univ.filter (fun j : Label => i ≠ j) = univ.erase i from
      Finset.ext fun j => by simp [ne_comm],card_erase_of_mem (mem_univ _)]
    norm_num [Label]
  have h₁ : ∑ i, ∑ j, g i j = 17*Labelled.trace F := by simp only [h,Labelled.trace, mul_sum]
  have h₂ : ∑ i, ∑ j, g j i = 17*Labelled.trace F := sum_comm.trans h₁
  have e (i j : Label) :
      (if i ≠ j then (F i i + F j j)/34 else 0) = (g i j + g j i)/34 := by
    by_cases he : i = j
    · simp [he,g]
    · simp [he, Ne.symm he,g]
  by simp only [e,← sum_div,sum_add_distrib,h₁,h₂]; ring

theorem shifted_nonneg (d : Bool) {Y : Configuration} (ha : Admissible Y) :
    0 ≤ ∑ i, ∑ j, shifted d Y i j :=
  have eq (i j : Label) :
      shifted d Y i j = ((if i ≠ j then zg d Y i j else 0) +
      (if i ≠ j then (zg d Y i i + zg d Y j j)/34 else 0)) / 2 :=
    if e : i = j then by simp [shifted,e]
    else by simp [shifted,e,z,zg,ha.2]
  have he : ∑ i, ∑ j, shifted d Y i j = (off (zg d Y) + Labelled.trace (zg d Y))/2 := by
    simp only [eq,← sum_div,sum_add_distrib,spread,off]
  (div_nonneg ((gram_nonneg d ha).trans_eq (off_total _).symm) (by norm_num)).trans_eq he.symm

theorem shifted_zero (d : Bool) (Y : Configuration) : Labelled.trace (shifted d Y) = 0 :=
  by simp [Labelled.trace,shifted]

end Thomson18.Crossing.Star

