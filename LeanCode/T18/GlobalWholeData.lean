import T18.GlobalWholeRows
import CAP.Core.PackedLemmas

/-! Fixed-size, integer-only degree-five and degree-six factor certificates.
The witness is the same row-major little-endian payload as in the whole
pass, after its one-byte tag. Signs are two's complement. -/
noncomputable section
namespace Thomson18.Whole.Factor
open Zonal Finset Matrix

def start : ℕ → ℕ
  | 0 => 0
  | 1 => 9
  | 2 => 12
  | 3 => 16
  | 4 => 19
  | 5 => 21
  | _ => 25

def rank (k : ℕ) : ℕ := start (k+1) - start k

def capacity (d : ℕ) : ℕ := 2^(16 * (18 * start d))

def signed (w t : ℕ) : ℤ :=
  let v := CAP.slot 16 w t
  if v < 32768 then v else (v:ℤ) - 65536

theorem signed_range (w t : ℕ) : -32768 ≤ signed w t ∧ signed w t < 32768 :=
  let h := CAP.slot_lt 16 w t
  by simp only [signed]; split <;> omega

def offset {d : ℕ} (k : Fin d) (r : Fin (rank k.val)) (i : Label) :=
  (start k.val + r.val)*18 + i.val

theorem offset_lt {d : ℕ} (hd : d = 5 ∨ d = 6) (k : Fin d)
    (r : Fin (rank k.val)) (i : Label) :
    offset k r i < 18 * start d :=
  have h : start (k.val+1) ≤ start d := by
    rcases hd with rfl | rfl <;> fin_cases k <;> decide
  have hr : r.val < start (k.val+1) - start k.val := r.isLt
  by unfold offset; omega

abbrev Blocks (d : ℕ) := (k : Fin d) → Matrix (Fin (rank k.val)) Label ℤ

def decode (d w : ℕ) : Blocks d := fun k r i => signed w (offset k r i)

def products {d : ℕ} (F : Blocks d) (i j : Label) (k : Fin d) : ℤ :=
  ((F k)ᵀ * F k) i j

abbrev Row (d : ℕ) := Fin 16 × Index d

def rowScore {d : ℕ} (g : ℕ) (F : Blocks d) (i j : Label) (t : Row d) : ℤ :=
  let a := knot d g i j t.1.val
  let b := knot d g i j (t.1.val+1)
  score (products F i j) (prices d a b t.2) (constant d a b t.2)

/-- Includes the signed rounding debit Σ min(0,z). These minima cover
192 rows per pair at degree five and 224 rows at degree six. -/
def minimum {d : ℕ} (g : ℕ) (F : Blocks d) (i j : Label) : ℤ :=
  univ.inf' ⟨(0,⟨0, by omega⟩),mem_univ _⟩ (rowScore g F i j)

theorem minimum_le {d : ℕ} (g : ℕ) (F : Blocks d) (i j : Label) (t : Row d) :
    minimum g F i j ≤ rowScore g F i j t :=
  Finset.inf'_le (rowScore g F i j) (mem_univ t)

/-- Sole numerical condition for one graph. The only witness is a bounded
natural number. No endpoint, floor, sign, row choice or trace is a premise. -/
def Certificate (d g : ℕ) : Prop :=
  ∃ w : ℕ, w < capacity d ∧ accept (total (decode d w) (minimum g (decode d w)))

end Thomson18.Whole.Factor

