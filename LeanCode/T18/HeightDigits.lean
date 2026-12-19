import T18.HeightDefs

noncomputable section
namespace Thomson18.Height

theorem digits_of_K {p} (h : K p) :
    StrictDigits p.1 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90 ∧
    StrictDigits p.2 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90 := by
  have ha := abs_le.mp h.1
  have hb := abs_le.mp h.2
  norm_num [m,R,StrictDigits] at ha hb ⊢
  constructor <;> constructor <;> linarith

theorem J_of_digits {p : ℝ × ℝ}
    (h₁ : StrictDigits p.1 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (h₂ : StrictDigits p.2 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) :
    J p := by
  norm_num [J,StrictDigits] at *
  constructor <;> constructor <;> linarith

end Thomson18.Height

