import T18.Labelled
import T18.QueueReduction

/-! §8.2. Five finite coefficient obligations suffice for the final
comparisons. This module fixes all five domains and target units, and
proves that the packed quadratic in the last file has the required
polynomial coefficients. -/
noncomputable section
namespace Thomson18.Labelled
open scoped RealInnerProductSpace
open Queue

/-- Compare the filled upper triangle of the integer domain with the
two directed intervals of the sheet. -/
def Sheet.Covers (S : Sheet) (w : ℕ) : Prop :=
  ∀ i j, i ≠ j →
    let a := ends w (min i j) (max i j)
    ((S.I i j).lo + 1) * 10^9 ≤ (a.1 : ℝ) ∧ (a.2 : ℝ) ≤ ((S.I i j).hi + 1) * 10^9

theorem Sheet.Covers.inBox {S : Sheet} {w : ℕ} (hc : S.Covers w) {Y : Configuration}
    (hy : Fits w Y) : InBox S.I Y :=
  fun i j hij =>
    have hm : min i j < max i j :=
      (lt_or_gt_of_ne hij).elim
        (fun h => by simpa only [min_eq_left h.le,max_eq_right h.le] using h)
        (fun h => by simpa only [min_eq_right h.le,max_eq_left h.le] using h)
    have hd : ⟪Y (min i j), Y (max i j)⟫ = ⟪Y i,Y j⟫ :=
      (lt_or_gt_of_ne hij).elim
        (fun h => by rw [min_eq_left h.le,max_eq_right h.le])
        (fun h => by rw [min_eq_right h.le,max_eq_left h.le,real_inner_comm])
    have hb := hy _ _ hm
    have hlo := (hc i j hij).1.trans hb.1
    have hhi := hb.2.trans (hc i j hij).2
    ⟨by linarith only [hlo,hd],by linarith only [hhi,hd]⟩

def Comparison (w : ℕ) (e : Label → Label → Uni) (b : ℝ) : Prop :=
  ∃ S : Sheet, S.Covers w ∧ S.Checks e b

theorem Comparison.certified {w : ℕ} {e : Label → Label → Uni} {b : ℝ}
    (h : Comparison w e b) : Certified (Fits w) e b :=
  let ⟨S,hc,hS⟩ := h
  ⟨S,hS,fun _ _ => hc.inBox⟩

theorem Comparison.excludes {w : ℕ} {b : ℝ} (h : Comparison w plainExtra b)
    (hb : U < b) : Excludes w :=
  fun _ ha hi => hb.trans_le (plain_bound h.certified ha hi)

/-- The original packed coefficients, interpreted as an ordinary polynomial. -/
def packedExtra (i j : Label) : Uni :=
  Polynomial.C ((coeff i j 0 : ℝ) / (5000*2^80)) +
  Polynomial.C ((coeff i j 1 : ℝ) / (5000*2^40)) * Polynomial.X +
  Polynomial.C ((coeff i j 2 : ℝ) / 5000) * Polynomial.X^2

theorem packedExtra_eq (i j : Label) (h : i < j) :
    packedExtra i j = penaltyExtra i j :=
  Polynomial.funext fun x => by
    simpa only [packedExtra,penaltyExtra,Polynomial.eval_add,Polynomial.eval_C,
       Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_neg,Polynomial.eval_sub,
       extra, mul_one_div] using extra_eq i j h x

/-- Each obligation involves only the given finite interval, matrix and
polynomial data. No quantification over configurations is left. -/
structure Five : Prop where
  a : Comparison soloA plainExtra (120088491809473857947 / 10^18)
  b : Comparison soloB plainExtra (120089266886320530219 / 10^18)
  c : Comparison soloC plainExtra (120088145833963175633 / 10^18)
  flip : Comparison flipBox plainExtra (120084853750897060345 / 10^18)
  last : Comparison deletionBox penaltyExtra B

theorem final_bounds (h : Five) : FinalBounds :=
  have a : Excludes soloA := h.a.excludes (by norm_num [U])
  have b : Excludes soloB := h.b.excludes (by norm_num [U])
  have c : Excludes soloC := h.c.excludes (by norm_num [U])
  ⟨fun p hp => by
     simp only [solos, List.mem_cons, List.not_mem_nil, or_false] at hp
     rcases hp with rfl | rfl | rfl
     · exact a
     · exact b
     · exact c,
   h.flip.excludes (by norm_num [U]),
   fun _ ha hi => penalized_bound h.last.certified ha hi⟩

end Thomson18.Labelled
