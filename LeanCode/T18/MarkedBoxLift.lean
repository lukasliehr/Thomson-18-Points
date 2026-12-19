import T18.MarkedBoxMatched
import T18.MarkedBoxCache

/-! Enlarge the mixed input once without re-evaluating the Gram circuits.
The only change in signed powers is a change of bias. -/
namespace Thomson18.Marked.Box12.Small
open CAP CAP.Bernstein Thomson18.Crossing.Bern
noncomputable section
set_option exponentiation.threshold 1500
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

def offset : ℕ := 2^599-2^232
def widened (X : ℕ) := repack 320 1184 12 2197 X + offset * ones 1184 2197

theorem widened_coef {X : ℕ} (hx : dataOk shape X = true) {i : ℕ} (hi : i < 2197) :
    coef Cache.P (widened X) i = coef shape X i := by
  have hd : Rep 320 12 X (slot 320 X) (2^233) := (data_rep shape X (by decide) hx).1
  have ha : repack 320 1184 12 2197 X = packSum 1184 2197 (slot 320 X) :=
    (congrArg (repack 320 1184 12 2197) hd.1).trans
      (repack_spec _ _ _ _ _ (by decide) (fun j _ => slot_lt _ _ j))
  have hb : widened X = packSum 1184 2197 (fun j => slot 320 X j + offset) := by
    rw [widened,ha,ones_eq _ _ (by decide),packSum_add]
    apply congrArg (fun t : ℕ => packSum 1184 2197 (slot 320 X) + t)
    simpa only [mul_one] using
      (packSum_mul 1184 2197 offset (fun _ => 1)).symm
  have hc : ∀ j, j < 2197 → slot 320 X j + offset < 2^1184 :=
    fun j hj => lt_of_le_of_lt (Nat.add_le_add (hd.2 j hj) (le_refl offset)) (by decide +kernel)
  change (slot 1184 (widened X) i:ℤ)-2^599 = (slot 320 X i:ℤ)-2^232
  rw [hb,slot_packSum _ _ _ hc _ hi,Nat.cast_add,
    show (offset:ℤ) = 2^599-2^232 by decide +kernel]
  ring

theorem widened_bound (x y z : ℝ) :
    Code.Mixed 4 x y z = pEval Cache.P (widened data) x y z / (scale:ℝ) := by
  have hx : dataOk shape data = true := by decide +kernel
  rw [mixed_bound]
  apply congrArg (fun t : ℝ => t / (scale:ℝ))
  rw [pEval,pEval,show Cache.P.n = 12 by rfl,show shape.n = 12 by rfl]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun i hi => ?_
  rw [widened_coef hx (digit_lt (Finset.mem_range.mp hi)
    (digit_lt (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)))]

#print axioms widened_bound
end
end Thomson18.Marked.Box12.Small
