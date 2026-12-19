import T18.LeafLinear

/-! Every active segment of the selected run meets the integer score.
The table hypotheses are shared by all leaves using the same grid. -/
namespace Thomson18.Leaf
open CAP Finset
open Ordered.D6 (Rows Segment Cell J)
noncomputable section
set_option maxHeartbeats 800000

def pCol (B : Coeff) (s : ℕ) (j : J) (k : Degree) := B (s*14+j.val) (some k)
def qCol (B : Coeff) (s : ℕ) (j : J) := B (s*14+j.val) none

structure ValidTable (W : ℕ → ℕ) (g : ℕ → ℤ) (B : Coeff) : Prop extends Catalog W B where
  rows : ∀ s, s < 32 → Rows (g s) (g (s+1)) (pCol B s) (qCol B s)

theorem dot_score (B : Coeff) (s : ℕ) (j : J) (w : Key → ℤ) (hw : w none = 2^30) :
    dot B w (s*14+j.val) + (∑ k, min 0 (w (some k))) =
      Zonal.score (fun k => w (some k)) (pCol B s j) (qCol B s j) := by
  simp only [dot, Fintype.sum_option, hw, Zonal.score, pCol, qCol, sum_add_distrib, add_assoc]

theorem cell_of_amount {W : ℕ → ℕ} {g : ℕ → ℤ} {B : Coeff} (ht : ValidTable W g B)
    {a b c d e f lo hi hint : ℕ}
    (h : amount W a b c d e f lo hi hint < bad) :
    Cell g (lo,hi) (fun k => weight a b c d e f (some k))
      ((amount W a b c d e f lo hi hint : ℤ) - priceOffset) :=
  let w := weight a b c d e f
  let hw := amount_sound h
  have hz := lin_cast ht.toCatalog a b c d e f hw.2.2.1
  have test : rowOK 448 (lo*14) ((hi-lo)*14) hint (combined 448 B w) = true :=
    hz ▸ hw.2.2.2.1
  let proof := rowOK_sound (m := 448) (b := B) (w := w) ⟨ht.small,hw.2.2.1⟩ test
  have hval : (amount W a b c d e f lo hi hint : ℤ) - priceOffset =
      lower (combined 448 B w) (lo*14) hint + ∑ k, min 0 (w (some k)) :=
    hz ▸ hw.2.2.2.2
  ⟨hw.1,hw.2.1, fun s hs hh =>
    ⟨pCol B s, qCol B s, ht.rows s (hh.trans_le hw.2.1),
      fun j =>
        have jlt : j.val < 14 := j.isLt
        have hh' : s*14 + j.val - lo*14 < (hi-lo)*14 := by omega
        have e : (s*14 + j.val - lo*14) + lo*14 = s*14 + j.val := by omega
        hval.trans_le <| (add_le_add_left
          ((proof.2.2 _ hh').trans_eq (congrArg (dot B w) e)) _).trans_eq
          (dot_score B s j w rfl)⟩⟩

end
end Thomson18.Leaf

