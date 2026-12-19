import T18.MatrixCoordinates
import T18.MatrixForm

/-! # Geometry of the checked coefficients -/
namespace Thomson18.LocalMatrix
open scoped RealInnerProductSpace
open Gap
noncomputable section

def Inside (X : Configuration) : Prop :=
  (∀ i : Label, ∀ k : Fin 3, E (xyz i k) (X i k)) ∧
  (∀ i : Label, ‖X i‖ = 1) ∧
  ∀ i j : Label, pole i j = true → ⟪X i, X j⟫ ^ 2 = 1

theorem inner_xyz (x y : Point) :
    ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem inside {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90)
    (had : Admissible (rings a b)) : Inside (rings a b) :=
  ⟨coordinates_sound ha hb, had.2,
    fun i j hp =>
      have ht : ∀ i : Label, i.val < 2 → i = 0 ∨ i = 1 := by decide
      have hi := ht i (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hp).1)
      have hj := ht j (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hp).2)
      have key : ∀ i j : Label, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
          ⟪rings a b i, rings a b j⟫ ^ 2 = 1
        | _, _, .inl rfl, .inl rfl => (congrArg (· ^ 2) (inner_xyz _ _)).trans
            (by norm_num : ((0:ℝ)*0 + 0*0 + (1)*(1))^2 = 1)
        | _, _, .inl rfl, .inr rfl => (congrArg (· ^ 2) (inner_xyz _ _)).trans
            (by norm_num : ((0:ℝ)*0 + 0*0 + (1)*(-1))^2 = 1)
        | _, _, .inr rfl, .inl rfl => (congrArg (· ^ 2) (inner_xyz _ _)).trans
            (by norm_num : ((0:ℝ)*0 + 0*0 + (-1)*(1))^2 = 1)
        | _, _, .inr rfl, .inr rfl => (congrArg (· ^ 2) (inner_xyz _ _)).trans
            (by norm_num : ((0:ℝ)*0 + 0*0 + (-1)*(-1))^2 = 1)
      key i j hi hj⟩

variable {X : Configuration}
theorem eProd (h : Inside X) (i j : Label) : E (prod i j) ⟪X i, X j⟫ :=
  (inner_xyz (X i) (X j)).symm ▸
    ePlus (ePlus (eTimes (h.1 i 0) (h.1 j 0)) (eTimes (h.1 i 1) (h.1 j 1)))
      (eTimes (h.1 i 2) (h.1 j 2))

theorem eU (h : Inside X) (i j : Label) : E (U i j) ‖X i-X j‖ :=
  have he : 2 - 2 * ⟪X i, X j⟫ = ‖X i-X j‖ ^ 2 := by
    linarith only [norm_sub_sq_real (X i) (X j), congrArg (fun r : ℝ => r^2) (h.2.1 i),
      congrArg (fun r : ℝ => r^2) (h.2.1 j)]
  have H := eSqrt (look witU i j) (eMinus e2 (eTimes e2 (eProd h i j)))
  (congrArg Real.sqrt he |>.trans (Real.sqrt_sq (norm_nonneg _))) ▸ H

theorem eA (h : Inside X) (i j : Label) :
    E (A i j) (Real.sqrt (2 * (1 - ⟪X i,X j⟫^2))) :=
  if hp : pole i j = true then by simpa [A, hp, h.2.2 i j hp] using e0
  else by simpa only [A, if_neg hp] using
    (eSqrt (look witA i j) (eTimes e2 (eMinus e1 (eSquare (eProd h i j)))))

theorem eH (h : Inside X) (i j : Label) : E (smallH i j) (Gap.h ⟪X i,X j⟫) :=
  ePlus (eTimes (eOver e1 e80) (eA h i j))
    (eOver (eTimes (ePlus e1 (eMag (eProd h i j))) (eSquare (eOver e1 e80))) e2)

theorem eV (h : Inside X) (i j : Label) :
    E (upperV i j) (Gap.V ⟪X i,X j⟫ ‖X i-X j‖) :=
  eSqrt (look witV i j) (ePlus (eSquare (eU h i j)) (eTimes e2 (eH h i j)))

theorem eC (h : Inside X) (i j : Label) :
    E (coeffC i j) (Gap.c ‖X i-X j‖ (Gap.V ⟪X i,X j⟫ ‖X i-X j‖)) :=
  let u := eU h i j
  let v := eV h i j
  eOver (eTimes e2 (ePlus (eTimes e2 u) v))
    (eTimes (eTimes (eCube u) v) (eSquare (ePlus u v)))

theorem both_ok (i j : Label) (ne : i ≠ j) :
    contain (coeffB i j) (B i j) = true ∧ contain (coeffT i j) (T i j) = true :=
  Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp (all_sound pair_check i j)).resolve_left
    fun eq => ne (Fin.ext (Nat.beq_eq.mp eq)))


theorem coefficient_bounds (h : Inside X) (i j : Label) (ne : i ≠ j) :
    E (B i j) (beta X i j) ∧ E (T i j) (half X i j) :=
  let c := eC h i j
  let ok := both_ok i j ne
  ⟨eContain (eOver (eTimes e240 c) (ePlus e240 c)) ok.1,
   eContain (eRecip (eTimes e2 (eCube (eU h i j)))) ok.2⟩

end
end Thomson18.LocalMatrix

