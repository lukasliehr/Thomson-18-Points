import T18.CenterData
import T18.Stationary

/-! From the penalized lower bound to the local comparison radius.
The Gram discrepancy uses *all* ordered pairs. The certificate charges
each unordered pair exactly once. -/

noncomputable section
namespace Thomson18
open scoped RealInnerProductSpace
open Finset

def U : ℝ := 120084467448 / 10^9
def B : ℝ := 120084467273564365992 / 10^18

def penal (Y : Configuration) (i j : Label) : ℝ :=
  (⟪Y i,Y j⟫ - Centers.tau i j)^2

def penalty (Y : Configuration) : ℝ :=
  ∑ i, ∑ j, if i < j then penal Y i j else 0

/-- The remaining global localization claim of Section 8 in certificate order. -/
def Localization : Prop :=
  ∀ Z : Configuration, Admissible Z → Gap.Stationary Z → energy Z ≤ U →
    ∃ σ : Equiv.Perm Label, B ≤ energy Z - penalty (Z ∘ σ) / 5000

def CenterBound (X : Configuration) : Prop :=
  ∀ i j, |⟪X i,X j⟫ - Centers.tau (Centers.order i) (Centers.order j)| < 1 / 10^9

def Near (X Y : Configuration) : Prop :=
  (∑ i, ∑ j, (⟪Y i,Y j⟫ - ⟪X i,X j⟫)^2) < 2 * (3/100:ℝ)^2

private theorem pair_split {Y : Configuration} (hy : Admissible Y) (i j : Label) :
    (if i < j then penal Y i j else 0) + (if j < i then penal Y j i else 0) = penal Y i j :=
  have sym : penal Y j i = penal Y i j := by
    rw [penal, real_inner_comm (Y i) (Y j), Centers.tau_symm j i, penal]
  (lt_trichotomy i j).elim
    (fun h => by simp [h,h.not_gt])
    (fun h => h.elim (fun he => by simp [he, penal, Centers.tau_diag, hy.2])
      (fun h => by simp [h,h.not_gt,sym]))

theorem penalty_twice {Y : Configuration} (hy : Admissible Y) :
    2 * penalty Y = ∑ i, ∑ j, penal Y i j :=
  let f := fun i j => if i < j then penal Y i j else 0
  calc
    _ = penalty Y + penalty Y := two_mul _
    _ = (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i := congrArg (penalty Y + ·) (sum_comm (f := f))
    _ = ∑ i, ∑ j, (f i j + f j i) := by simp only [sum_add_distrib]
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => pair_split hy i j

theorem perm_adm {Z : Configuration} (hz : Admissible Z) (σ : Equiv.Perm Label) :
    Admissible (Z ∘ σ) := ⟨hz.1.comp σ.injective, fun i => hz.2 (σ i)⟩

theorem perm_energy (Z : Configuration) (σ : Equiv.Perm Label) : energy (Z ∘ σ) = energy Z :=
  energy_congruent ⟨σ,LinearIsometryEquiv.refl ℝ Point,fun _ => rfl⟩

private theorem weighted_sq {x t : ℝ} (h : |x-t| < 1/10^9) (y : ℝ) :
    (y-x)^2 ≤ 101/100 * (y-t)^2 + 101 * (1/10^9:ℝ)^2 :=
  have hh : (x-t)^2 ≤ (1/10^9:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h.le 2
  by nlinarith only [hh, sq_nonneg ((y-t) + 100 * (x-t))]

private theorem penalty_reindex {Y : Configuration} (hy : Admissible Y) (σ : Equiv.Perm Label) :
    (∑ i, ∑ j, penal Y (σ i) (σ j)) = 2 * penalty Y :=
  calc
    _ = ∑ i, ∑ j, penal Y (σ i) j := sum_congr rfl fun i _ => Equiv.sum_comp σ (penal Y (σ i))
    _ = ∑ i, ∑ j, penal Y i j := Equiv.sum_comp σ (fun i => ∑ j, penal Y i j)
    _ = _ := (penalty_twice hy).symm

private theorem penalty_sum {Y : Configuration} (hy : Admissible Y) (σ : Equiv.Perm Label) :
    (∑ i, ∑ j, (101/100 * penal Y (σ i) (σ j) + 101 * (1/10^9:ℝ)^2)) =
      101/100 * (2 * penalty Y) + 101 * (18 * (18 * (1/10^9:ℝ)^2)) := by
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    Label, nsmul_eq_mul, Nat.cast_ofNat, penalty_reindex hy σ]

/-- An exact weighted-square estimate avoids introducing a decimal square root. -/
theorem near_of_penalty {X Y : Configuration} (hx : CenterBound X) (hy : Admissible Y)
    (hp : B ≤ U - penalty Y / 5000) :
    Near X (Y ∘ Centers.order) :=
  let σ := Centers.order
  have num : 101/100 * (2 * penalty Y) + 101 * (18 * (18 * (1/10^9:ℝ)^2)) <
      2 * (3/100:ℝ)^2 :=
    have bound : 120084467273564365992 / (10:ℝ)^18 ≤
        120084467448 / 10^9 - penalty Y / 5000 := hp
    by linarith only [bound]
  show (∑ i, ∑ j, (⟪Y (σ i), Y (σ j)⟫ - ⟪X i,X j⟫)^2) < _ from
    (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      weighted_sq (hx i j) ⟪Y (σ i), Y (σ j)⟫).trans_lt ((penalty_sum hy σ).trans_lt num)

set_option maxHeartbeats 800000 in
theorem localized_minimizer (hl : Localization) {X Z : Configuration}
    (ha : Admissible X) (hu : energy X ≤ U) (hc : CenterBound X) (hz : minimizes Z) :
    ∃ σ : Equiv.Perm Label, Near X (Z ∘ σ) :=
  have he := (hz.2 X ha).trans hu
  let ⟨σ,hp⟩ := hl Z hz.1 (stationary_of_minimizes hz) he
  have hpu : B ≤ U - penalty (Z ∘ σ) / 5000 := hp.trans (sub_le_sub he le_rfl)
  have hn : Near X ((Z ∘ σ) ∘ Centers.order) := near_of_penalty hc (perm_adm hz.1 σ) hpu
  ⟨Centers.order.trans σ, hn⟩

end Thomson18
