import T18.FactorGram
import T18.LeafPacked

/-! Signed packed dot products, with the actual negative rounding debit. -/
noncomputable section
namespace Thomson18.FactorReplay
open CAP Finset Leaf
set_option maxHeartbeats 1000000

abbrev Key := Option (Fin 6)
def weight (v : Fin 6 → ℕ) : Key → ℤ
  | none => 2^30
  | some k => (v k:ℤ) - 17179869184

def lookup : Key → ℕ
  | none => 0
  | some i => i.val + 1

def coeff (cols : ℕ → ℕ) (j : ℕ) (k : Key) := unpack (cols (lookup k)) j
def field (m : ℕ) (cols : ℕ → ℕ) (v : Fin 6 → ℕ) : ℤ :=
  2^62 * (ones 64 m : ℤ) + ∑ k, weight v k * unbias m (cols (lookup k))

theorem sumKey (f : Key → ℤ) :
    ∑ k, f k = f none + (f (some 0) + (f (some 1) + (f (some 2) +
      (f (some 3) + (f (some 4) + f (some 5)))))) :=
  (Fintype.sum_option f).trans (congrArg (f none + ·) (sum6 fun k => f (some k)))

theorem abs_nat (x : ℕ) :
    |(x:ℤ)-17179869184| = (x:ℤ) + 2*(↑(17179869184 - x : ℕ) : ℤ) - 17179869184 := by
  rw [abs_eq_max_neg]
  omega

theorem neg_nat (x : ℕ) :
    min 0 ((x:ℤ)-17179869184) = -(↑(17179869184 - x : ℕ) : ℤ) := by omega

def debit (v : Fin 6 → ℕ) := loss (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

theorem loss_eq (v : Fin 6 → ℕ) :
    (∑ i : Fin 6, min 0 (weight v (some i))) = -(debit v : ℤ) := by
  simp only [debit,loss,neg,S6_eq,sum6,weight,Nat.cast_add,neg_nat,Nat.sub_eq]
  omega

theorem budget (v : Fin 6 → ℕ)
    (h : S6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) + 2*debit v < 119185342464) :
    ∑ k, |weight v k| < 2^34 ∧ debit v ≤ 2^34 := by
  simp only [S6_eq,debit,loss,neg,Nat.sub_eq,sumKey,weight,abs_nat,
    abs_of_nonneg (show (0:ℤ) ≤ 2^30 by decide)] at h ⊢
  omega

theorem sub_cast {a b : ℕ} {z : ℤ} (hz : 0 ≤ z) (he : (a:ℤ) - b = z) :
    ((Nat.sub a b : ℕ) : ℤ) = z :=
  (Nat.cast_sub (by omega : b ≤ a)).trans he

def word (m : ℕ) (cols : ℕ → ℕ) (v : Fin 6 → ℕ) :=
  combine m cols (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

theorem word_eq (m : ℕ) (cols : ℕ → ℕ) (v : Fin 6 → ℕ)
    (hp : 0 ≤ field m cols v) : (word m cols v : ℤ) = field m cols v := by
  apply sub_cast hp
  simp only [S6_eq, Nat.mul_eq, Nat.add_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    field, sumKey, weight, unbias, lookup,
    show (0:Fin 6).val + 1 = 1 by rfl, show (1:Fin 6).val + 1 = 2 by rfl,
    show (2:Fin 6).val + 1 = 3 by rfl, show (3:Fin 6).val + 1 = 4 by rfl,
    show (4:Fin 6).val + 1 = 5 by rfl, show (5:Fin 6).val + 1 = 6 by rfl]
  ring

theorem combined_field {m : ℕ} {cols : ℕ → ℕ} (v : Fin 6 → ℕ)
    (hc : ∀ k : Key, columnOK m (cols (lookup k)) = true) :
    field m cols v = combined m (coeff cols) (weight v) :=
  congrArg (2^62 * (ones 64 m:ℤ) + ·) <| sum_congr rfl fun k _ =>
    congrArg (weight v k * ·) (column_sum (hc k))

def priceOffset : ℤ := 2^62 + 2^34
end Thomson18.FactorReplay

