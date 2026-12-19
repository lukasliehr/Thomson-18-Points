import T18.PriceCore
import T18.PriceFast

noncomputable section
namespace Thomson18.PriceCore
open Whole

theorem column_eq (i : Fin 9) :
    tableAt i.val = ((Prices.columns i).base, (Prices.columns i).prices) := by
  fin_cases i <;> rfl

theorem test_sound (g t : ℕ) (ht : test t g = true) : Cover.Priced true (PriceScan.graph g) :=
  have hc : PriceScan.Fast.safe (Prices.columns (col t)) g = true := by
    unfold test at ht
    rw [column_eq] at ht
    exact ht
  PriceScan.Fast.safe_sound hc

theorem sound {xs : List Block} (h : Group xs) : Cover.PriceAudit xs :=
  fun b hb i hi hl hu =>
    have hw : (Nat.ble 1 (tag b i) && Nat.ble (tag b i) 9) = true :=
      Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hl,Nat.ble_eq.mpr hu⟩
    have h0 : good b i = true := h b hb i (Nat.zero_le _) (by simpa only [Nat.zero_add] using hi)
    test_sound (key b i) (tag b i) (by simpa only [good, hw, if_true] using h0)

#print axioms sound
end Thomson18.PriceCore
