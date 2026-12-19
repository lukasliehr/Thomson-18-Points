import T18.CenterBalls
import T18.Penalty

noncomputable section
namespace Thomson18.Centers
open CAP.Interval
open scoped RealInnerProductSpace

/-- A discrepancy of 1000 ticks at 40 bits is strictly below the required tolerance. -/
theorem check_sound {x : ℝ} {t : ℤ} {v : Ball} (hv : Holds v x) (hc : check v t = true) :
    |x - (t : ℝ)/2^40| < 1/10^9 :=
  have hp := (Bool.and_eq_true _ _).mp (show (v.2.2 && Nat.ble (((v.1 : ℤ) - bias - t).natAbs + v.2.1) 1000) = true from hc)
  have h₁ : |x * 2^40 - ((v.1 : ℝ) - bias)| ≤ (v.2.1 : ℝ) := hv hp.1
  have hh : ((v.1 : ℤ) - bias - t).natAbs + v.2.1 ≤ 1000 := Nat.ble_eq.mp hp.2
  have h₂ : |(v.1 : ℝ) - bias - t| + v.2.1 ≤ 1000 :=
    have hcast : (((((v.1 : ℤ) - bias - t).natAbs + v.2.1 : ℕ) : ℝ)) ≤ 1000 :=
      by exact_mod_cast hh
    by simpa using hcast
  have h₃ := abs_le.mp h₁
  have h₄ := abs_le.mp (le_sub_iff_add_le.mpr h₂)
  abs_lt.mpr ⟨by linarith only [h₃.1,h₄.1], by linarith only [h₃.2,h₄.2]⟩

theorem ring_centers {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) :
    CenterBound (rings a b) :=
  let hr := rows (encA ha) (encB hb)
  fun i j => check_sound (dot_enc (hr i) (hr j)) (check_all i j)

#print axioms ring_centers
end Thomson18.Centers
