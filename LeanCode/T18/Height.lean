import T18.HeightBridge
import T18.HeightExtract
import T18.HeightDigits
import T18.HeightMinimum

/-! Restricted minimization by a quadratic lower support.

The interval proof gives exact divided differences for every p,q in J, so a
boundary Hessian or differentiability hypothesis is unnecessary. At m the
linear part is strictly smaller than R in the one-norm. The positive
quadratic part holds uniformly on J. -/
noncomputable section
namespace Thomson18.Height

theorem continuousOn_f : ContinuousOn f {p | J p} :=
  Cert.g277.cont.congr (fun p hp => value p hp)

theorem lowerSupports : LowerSupports :=
  fun p hp => ⟨Cert.s277.a p, Cert.s277.b p, fun e => e.symm ▸ Cert.gradient Cert.g277,
    fun q hq => (Cert.lower Cert.g277 hp hq).trans_eq
      (congrArg₂ (· - ·) (value q hq).symm (value p hp).symm)⟩

theorem energy_digits_of_K {p} (h : K p) :
    StrictDigits (f p)
      1200844674474923186430879863802260987762809341873729040434494099583336579326092259505532346126945306232 100 :=
  let d := digits_of_K h
  (value p (J_of_digits d.1 d.2)).symm ▸ Cert.digits Cert.g277 p h

theorem exists_restricted :
    ∃ p, K p ∧ ∀ q, J q → p ≠ q → f p < f q :=
  exists_restricted_of continuousOn_f lowerSupports

end Thomson18.Height

