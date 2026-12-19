import T18.LabelledWitness
import T18.LabelledDirected

/-! Section 8. The analytic comparison used on the four unpenalized
domains and on the union of fifteen penalized domains. The finite
polynomial witnesses remain explicit input to these two theorems. -/
noncomputable section
namespace Thomson18.Labelled

def plainExtra : Label → Label → Uni := fun _ _ => 0

def penaltyExtra (i j : Label) : Uni :=
  -((Polynomial.X - Polynomial.C (Centers.tau i j))^2) * Polynomial.C (1/5000 : ℝ)

theorem plain_eval (Y : Configuration) : off (extras plainExtra Y) = 0 := by
  simp [extras,plainExtra,off]

theorem penalty_eval (Y : Configuration) :
    extras penaltyExtra Y = fun i j => -penal Y i j / 5000 :=
  funext fun i => funext fun j => by
    simp [extras,penaltyExtra,penal,div_eq_mul_inv]

def Certified (box : Configuration → Prop) (e : Label → Label → Uni) (b : ℝ) : Prop :=
  ∃ S : Sheet, S.Checks e b ∧ ∀ Y, Admissible Y → box Y → InBox S.I Y

def Plain (box : Configuration → Prop) (b : ℝ) : Prop := Certified box plainExtra b
def Penalized (box : Configuration → Prop) (b : ℝ) : Prop := Certified box penaltyExtra b

theorem plain_bound {box : Configuration → Prop} {b : ℝ} (h : Plain box b)
    {Y : Configuration} (hy : Admissible Y) (hY : box Y) : b ≤ energy Y :=
  let ⟨_,hS,hi⟩ := h
  by simpa only [plain_eval, zero_div,add_zero] using Sheet.bound_sound hS hy (hi _ hy hY)

theorem penalized_bound {box : Configuration → Prop} {b : ℝ} (h : Penalized box b)
    {Y : Configuration} (hy : Admissible Y) (hY : box Y) :
    b ≤ energy Y - penalty Y / 5000 :=
  let ⟨_,hS,hi⟩ := h
  by simpa only [penalty_eval,off_penalty Y hy,sub_eq_add_neg] using
    Sheet.bound_sound hS hy (hi _ hy hY)

end Thomson18.Labelled
