import T18.GraphBoundsCounts

/-! Exact subtraction of the two crossing multipliers. -/
noncomputable section
namespace Thomson18.Crossing.Price
open scoped RealInnerProductSpace
open CAP.Wsos CAP.ThreePoint Finset

open Labelled

def mu : ℝ := 325190419464344/2^48
def sigma : ℝ := 282587826691480/2^48
def charge : Kind → ℝ → ℝ
  | .side,t => mu * penalty t
  | .diagonal,t => -(mu * (0.852*(t-0.35))) + sigma * (t-0.36)
  | .inter,_ => 0
  | .ordinary,_ => 0

def adjustment (Y : Configuration) (i j : Label) := -charge (kind i j) ⟪Y i,Y j⟫

private def four : Finset Label := {0,1,2,3}

private theorem outside : ∀ i : Label, i ∉ four → marked i = false :=
  by decide +kernel

theorem at_four (Y : Configuration) :
    off (adjustment Y) = ∑ i ∈ four, ∑ j ∈ four, if i ≠ j then adjustment Y i j else 0 :=
  have h₁ (i : Label) (hi : i ∉ four) (j : Label) : adjustment Y i j = 0 := by
    cases h : marked j <;> simp [adjustment,kind,outside i hi,charge,h]
  have h₂ (i : Label) (j : Label) (hj : j ∉ four) : adjustment Y i j = 0 := by
    cases h : marked i <;> simp [adjustment,kind,outside j hj,charge,h]
  calc
    _ = ∑ i ∈ four, ∑ j, if i ≠ j then adjustment Y i j else 0 :=
      (sum_subset (subset_univ four) (fun i _ hi => by simp [h₁ i hi])).symm
    _ = _ := sum_congr rfl fun i _ =>
      (sum_subset (subset_univ four) (fun j _ hj => by simp [h₂ i j hj])).symm

def geom (Y : Configuration) :=
  Constraints ⟪Y 0,Y 1⟫ ⟪Y 2,Y 3⟫ ⟪Y 0,Y 2⟫ ⟪Y 0,Y 3⟫ ⟪Y 1,Y 2⟫ ⟪Y 1,Y 3⟫

def score (Y : Configuration) :=
  penalty ⟪Y 0,Y 2⟫ + penalty ⟪Y 0,Y 3⟫ + penalty ⟪Y 1,Y 2⟫ + penalty ⟪Y 1,Y 3⟫ -
    0.852 * (⟪Y 0,Y 1⟫ + ⟪Y 2,Y 3⟫ - 2*0.35)

private theorem sum_four (f : Label → ℝ) :
    ∑ i ∈ four, f i = f 0 + (f 1 + (f 2 + f 3)) := by
  rw [four,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]

theorem off_eq (Y : Configuration) :
    off (adjustment Y) =
      -2 * (mu * score Y + sigma * (⟪Y 0,Y 1⟫ + ⟪Y 2,Y 3⟫ - 0.72)) := by
  have h02 : (0:Label) ≠ 2 := by decide
  have h03 : (0:Label) ≠ 3 := by decide
  have h12 : (1:Label) ≠ 2 := by decide
  have h13 : (1:Label) ≠ 3 := by decide
  have h23 : (2:Label) ≠ 3 := by decide
  norm_num [at_four,sum_four,adjustment,score,kind,marked,Nat.blt_eq,charge,
    h02,h03,h12,h13,h23,h02.symm,h03.symm,h12.symm,h13.symm,h23.symm,real_inner_comm] <;> ring

theorem charged {Y : Configuration} (hg : geom Y) (hu : 0.72 ≤ ⟪Y 0,Y 1⟫ + ⟪Y 2,Y 3⟫) :
    off (adjustment Y) ≤ 0 :=
  have hm : 0 ≤ mu := by norm_num [mu]
  have hd : 0 ≤ sigma := by norm_num [sigma]
  have hs : 0 ≤ score Y := sub_nonneg.mpr hg.crossing
  (off_eq Y).trans_le (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (add_nonneg (mul_nonneg hm hs) (mul_nonneg hd (sub_nonneg.mpr hu))))


end Thomson18.Crossing.Price

