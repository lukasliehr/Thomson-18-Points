import T18.PriceParts.Column0
import T18.PriceParts.Column1
import T18.PriceParts.Column2
import T18.PriceParts.Column3
import T18.PriceParts.Column4
import T18.PriceParts.Column5
import T18.PriceParts.Column6
import T18.PriceParts.Column7
import T18.PriceParts.Column8
import T18.PriceSound

/-! All coarse and refined entries in the nine histogram certificates. -/
noncomputable section
namespace Thomson18.Prices
open Zonal
open scoped RealInnerProductSpace

def columns : Fin 9 → Column := ![col0,col1,col2,col3,col4,col5,col6,col7,col8]

theorem valid_columns (j : Fin 9) : valid (columns j) = true := by
  fin_cases j <;> [exact checked0; exact checked1; exact checked2; exact checked3;
    exact checked4; exact checked5; exact checked6; exact checked7; exact checked8]

theorem histogram_bounds (j : Fin 9) {i : ℕ} (hi : i < 210)
    (hf : feasible i = true) {t : ℝ} (ht : Inside i t) :
    (weight (columns j) i : ℝ) ≤ -shareSum (columns j) i (shift i t) + (columns j).loss :=
  price_le (valid_columns j) hi hf ht

abbrev Index := Label → Label → ℕ

def score (c : Column) (k : Index) : ℤ :=
  c.base + pairs fun i j => weight c (k i j)

def charge (c : Column) (k : Index) (X : Configuration) : ℝ :=
  pairs fun i j => -shareSum c (k i j) (shift (k i j) ⟪X i, X j⟫)

def Covers (k : Index) (X : Configuration) : Prop :=
  ∀ i j, i < j → k i j < 210 ∧ feasible (k i j) = true ∧ Inside (k i j) ⟪X i,X j⟫

private theorem pairs_constant (x : ℝ) : pairs (fun _ _ => x) = 153*x :=
  have h := pair_trace (fun _ _ => x) (fun _ _ => rfl)
  have h' : 18*x + 2 * pairs (fun _ _ => x) = 18 * (18*x) := by
    simpa [pairs_scale, Label] using h
  by linarith only [h']

theorem score_le {j : Fin 9} {k : Index} {X : Configuration} (h : Covers k X) :
    (score (columns j) k : ℝ) ≤
      (columns j).base + (charge (columns j) k X + 153 * ((columns j).loss:ℝ)) :=
  let c := columns j
  let f := fun a b => -shareSum c (k a b) (shift (k a b) ⟪X a,X b⟫)
  calc
    _ = (c.base:ℝ) + pairs (fun a b => (weight c (k a b) : ℝ)) := by
      simp only [score, Int.cast_add, Zonal.pairs, Int.cast_sum, apply_ite Int.cast, Int.cast_zero, c]
    _ ≤ (c.base:ℝ) + pairs (fun a b => f a b + c.loss) :=
      add_le_add le_rfl (pairs_le fun a b hab =>
        let hh := h a b hab
        histogram_bounds j hh.1 hh.2.1 hh.2.2)
    _ = _ := by rw [pairs_add f (fun _ _ => (c.loss:ℝ)), pairs_constant]; rfl

theorem reject {j : Fin 9} {k : Index} {X : Configuration} (h : Covers k X)
    (hw : 0 ≤ score (columns j) k)
    (ht : (columns j).base + (charge (columns j) k X + 153*((columns j).loss:ℝ)) <
      2^49*(energy X-U)) : U < energy X :=
  have hs : (0 : ℝ) ≤ score (columns j) k := by exact_mod_cast hw
  have he := hs.trans_lt ((score_le (j := j) h).trans_lt ht)
  by linarith only [he]

#print axioms histogram_bounds
#print axioms reject
end Thomson18.Prices
