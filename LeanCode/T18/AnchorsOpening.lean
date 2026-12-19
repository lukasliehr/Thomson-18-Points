import T18.AnchorsInitial
import T18.Stationary

/-! # Opening force and the marked-pair reduction (§3.1) -/
noncomputable section
namespace Thomson18.Anchors
open Finset
open scoped RealInnerProductSpace

def rest (i j : Label) : Finset Label := (univ.erase i).erase j

theorem rest_comm (i j : Label) : rest i j = rest j i := Finset.erase_right_comm

theorem rest_card {i j : Label} (h : i ≠ j) : (rest i j).card = 16 := by
  rw [rest, card_erase_of_mem (mem_erase.mpr ⟨h.symm, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem rest_split (f : Label → ℝ) {i j : Label} (h : i ≠ j) :
    (∑ k, f k) = f i + (f j + ∑ k ∈ rest i j, f k) :=
  ((add_sum_erase _ f (mem_univ i)).symm).trans
    (congrArg (f i + ·) (add_sum_erase _ f (mem_erase.mpr ⟨h.symm, mem_univ j⟩)).symm)

def price (X : Configuration) (i j : Label) := ‖X i - X j‖⁻¹

def remaining (X : Configuration) (i j : Label) :=
  (∑ k ∈ rest i j, ∑ l ∈ rest i j, price X k l) / 2

theorem price_symm (X : Configuration) (i j : Label) :
    price X i j = price X j i := congrArg Inv.inv (norm_sub_rev _ _)

theorem price_self (X : Configuration) (i : Label) : price X i i = 0 := by
  simp [price]

theorem marked_energy (X : Configuration) {i j : Label} (h : i ≠ j) :
    energy X = price X i j + remaining X i j +
      ∑ k ∈ rest i j, (price X i k + price X j k) :=
  have subrow : ∀ k, (∑ l, price X k l) =
      price X i k + (price X j k + ∑ l ∈ rest i j, price X k l) :=
    fun k => by rw [rest_split (price X k) h, price_symm X k i, price_symm X k j]
  have restrow : (∑ k ∈ rest i j, ∑ l, price X k l) =
      ∑ k ∈ rest i j, (price X i k + (price X j k + ∑ l ∈ rest i j, price X k l)) :=
    sum_congr rfl fun k _ => subrow k
  have total : 2 * energy X = ∑ k, ∑ l, price X k l := twice_energy X
  by
    rw [rest_split (fun k => ∑ l, price X k l) h, restrow, subrow i, subrow j,
      price_self, price_self, price_symm X j i, sum_add_distrib, sum_add_distrib] at total
    rw [remaining, sum_add_distrib]
    linarith only [total]

def openingRow (X : Configuration) (i j k : Label) :=
  (‖X i - X k‖⁻¹)^3 * tangentProduct X i j k

def openTerm (X : Configuration) (i j k : Label) :=
  openingRow X i j k + openingRow X j i k

variable {X : Configuration} {i j : Label}

theorem half_open (ha : Admissible X) (hs : Gap.Stationary X) (h : i ≠ j) :
    (1 + ⟪X i,X j⟫) * price X i j / 2 + ∑ k ∈ rest i j, openingRow X i j k = 0 :=
  calc
    _ = openingRow X i j j + ∑ k ∈ rest i j, openingRow X i j k :=
      congrArg (· + _) (force_diag ha h).symm
    _ = ∑ k ∈ univ.erase i, openingRow X i j k :=
      add_sum_erase _ _ (mem_erase.mpr ⟨h.symm, mem_univ _⟩)
    _ = 0 := directed_force hs i j

theorem opening_force (ha : Admissible X) (hs : Gap.Stationary X) (h : i ≠ j) :
    (1 + ⟪X i,X j⟫) * price X i j + ∑ k ∈ rest i j, openTerm X i j k = 0 :=
  have h' := half_open ha hs h.symm
  by
    rw [rest_comm j i, price_symm X j i, real_inner_comm] at h'
    simp only [openTerm, sum_add_distrib]
    linarith only [h', half_open ha hs h]

def test (X : Configuration) (i j : Label) (c C : ℝ) (L : Label → ℝ) (k : Label) :=
  (1 + c * (1 + ⟪X i,X j⟫)) * price X i j + C - 120.08446745 +
    16 * (price X i k + price X j k + L k + c * openTerm X i j k)

theorem test_bound (ha : Admissible X) (hs : Gap.Stationary X)
    (h : i ≠ j) {c C : ℝ} {L : Label → ℝ}
    (hL : C + (∑ k ∈ rest i j, L k) ≤ remaining X i j) :
    (∑ k ∈ rest i j, test X i j c C L k) ≤ 16 * (energy X - 120.08446745) :=
  have hf := congrArg (fun x => c*x) (opening_force ha hs h)
  by
    simp only [test, sum_add_distrib, sum_const, rest_card h, nsmul_eq_mul, Nat.cast_ofNat,
      ← mul_sum, marked_energy X h]
    linarith only [hf,hL]

theorem marked_contradiction (ha : Admissible X) (hs : Gap.Stationary X)
    (he : energy X ≤ 120.08446745) (h : i ≠ j) {c C : ℝ} {L : Label → ℝ}
    (hL : C + (∑ k ∈ rest i j, L k) ≤ remaining X i j)
    (ht : ∀ k ∈ rest i j, 0 < test X i j c C L k) : False :=
  have hn : (rest i j).Nonempty := card_pos.mp ((rest_card h).symm ▸ (by decide : 0 < 16))
  have hp := sum_pos ht hn
  have hb := test_bound (c := c) ha hs h hL
  by linarith only [hp,hb,he]

end Thomson18.Anchors

