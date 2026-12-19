import T18.MatrixMargin
import T18.GapCoercive

/-! # Local quadratic certificate in natural ring order -/
namespace Thomson18.LocalMatrix

theorem coercive {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90)
    (had : Admissible (rings a b)) :
    Gap.Coercive (rings a b) :=
  coercive_of_pos (matrix_pos ha hb had)

#print axioms coercive

end Thomson18.LocalMatrix

