import T18.Basic

/-! Rotoreflection and reflection acting simultaneously on all heights. -/
noncomputable section
namespace Thomson18.Generators
open scoped RealInnerProductSpace

def s : Equiv.Perm Label where
  toFun := ![1,0,14,15,16,17,11,12,13,10,6,7,8,9,3,4,5,2]
  invFun := ![1,0,17,14,15,16,10,11,12,13,9,6,7,8,2,3,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def f : Equiv.Perm Label where
  toFun := ![0,1,2,5,4,3,9,8,7,6,10,13,12,11,17,16,15,14]
  invFun := ![0,1,2,5,4,3,9,8,7,6,10,13,12,11,17,16,15,14]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def spin : Point →ₗ[ℝ] Point where
  toFun x := !₂[(x 0 - x 1)/Real.sqrt 2, (x 0 + x 1)/Real.sqrt 2, -x 2]
  map_add' x y := PiLp.ext fun k => by fin_cases k <;> simp <;> ring
  map_smul' t x := PiLp.ext fun k => by fin_cases k <;> simp <;> ring

def flip : Point →ₗ[ℝ] Point where
  toFun x := !₂[x 0,-x 1,x 2]
  map_add' x y := PiLp.ext fun k => by fin_cases k <;> simp <;> ring
  map_smul' t x := PiLp.ext fun k => by fin_cases k <;> simp

theorem spin_inner (x y : Point) : ⟪spin x, spin y⟫ = ⟪x,y⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, spin, div_mul_div_comm,
    Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)] <;> ring

theorem flip_inner (x y : Point) : ⟪flip x, flip y⟫ = ⟪x,y⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, flip]

def S : Point ≃ₗᵢ[ℝ] Point :=
  (spin.isometryOfInner spin_inner).toLinearIsometryEquiv rfl

def F : Point ≃ₗᵢ[ℝ] Point :=
  (flip.isometryOfInner flip_inner).toLinearIsometryEquiv rfl

theorem S_apply (x : Point) :
    S x = !₂[(x 0 - x 1)/Real.sqrt 2, (x 0 + x 1)/Real.sqrt 2, -x 2] := rfl
theorem F_apply (x : Point) : F x = !₂[x 0,-x 1,x 2] := rfl

private theorem two_steps (x : ℝ) : (x / Real.sqrt 2) / Real.sqrt 2 = x / 2 := by
  rw [div_div, Real.mul_self_sqrt (by norm_num)]

private theorem stepS (x y z u v w : ℝ) (h : (x-y)/Real.sqrt 2 = u ∧ (x+y)/Real.sqrt 2 = v ∧ -z = w) :
    S !₂[x,y,z] = !₂[u,v,w] :=
  by rw [← h.1, ← h.2.1, ← h.2.2]; rfl
private theorem stepF (x y z u v w : ℝ) (h : x = u ∧ -y = v ∧ z = w) :
    F !₂[x,y,z] = !₂[u,v,w] :=
  by rw [← h.1, ← h.2.1, ← h.2.2]; rfl

private theorem from_diag (x : ℝ) : Real.sqrt (x / 2) / Real.sqrt 2 = Real.sqrt x / 2 :=
  by rw [Real.sqrt_div' x (by norm_num),two_steps]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1500000 in
theorem S_rings (a b : ℝ) (i : Label) : S (rings a b i) = rings a b (s i) :=
  let u := Real.sqrt (1 - a^2)
  let v := Real.sqrt ((1 - b^2) / 2)
  let w := Real.sqrt (1 - b^2)
  let z := Real.sqrt ((1 - a^2) / 2)
  have hu : u / Real.sqrt 2 = z := (Real.sqrt_div' (1-a^2) (by norm_num : (0:ℝ) ≤ 2)).symm
  have hw : w / Real.sqrt 2 = v := (Real.sqrt_div' (1-b^2) (by norm_num : (0:ℝ) ≤ 2)).symm
  have hv : v / Real.sqrt 2 = w / 2 := from_diag (1 - b^2)
  have hz : z / Real.sqrt 2 = u / 2 := from_diag (1 - a^2)
  by
    fin_cases i
    · exact stepS 0 0 1 0 0 (-1) (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS 0 0 (-1) 0 0 1 (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS u 0 a z z (-a) (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS 0 u a (-z) z (-a) (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS (-u) 0 a (-z) (-z) (-a) (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS 0 (-u) a z (-z) (-a) (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS v v b 0 w (-b) (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS (-v) v b (-w) 0 (-b) (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS (-v) (-v) b 0 (-w) (-b) (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS v (-v) b w 0 (-b) (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS w 0 (-b) v v b (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS 0 w (-b) (-v) v b (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS (-w) 0 (-b) (-v) (-v) b (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS 0 (-w) (-b) v (-v) b (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS z z (-a) 0 u a (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS (-z) z (-a) (-u) 0 a (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS (-z) (-z) (-a) 0 (-u) a (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)
    · exact stepS z (-z) (-a) u 0 a (by
        refine ⟨?_, ?_, ?_⟩ <;> (try simp only [add_div, sub_div, neg_div, hv, hz, hu, hw]) <;> ring1)

set_option maxHeartbeats 1500000 in
theorem F_rings (a b : ℝ) (i : Label) : F (rings a b i) = rings a b (f i) :=
  let u := Real.sqrt (1 - a^2)
  let v := Real.sqrt ((1 - b^2) / 2)
  let w := Real.sqrt (1 - b^2)
  let z := Real.sqrt ((1 - a^2) / 2)
  by
    fin_cases i
    · exact stepF 0 0 1 0 0 1 (by simp)
    · exact stepF 0 0 (-1) 0 0 (-1) (by simp)
    · exact stepF u 0 a u 0 a (by simp)
    · exact stepF 0 u a 0 (-u) a (by simp)
    · exact stepF (-u) 0 a (-u) 0 a (by simp)
    · exact stepF 0 (-u) a 0 u a (by simp)
    · exact stepF v v b v (-v) b (by simp)
    · exact stepF (-v) v b (-v) (-v) b (by simp)
    · exact stepF (-v) (-v) b (-v) v b (by simp)
    · exact stepF v (-v) b v v b (by simp)
    · exact stepF w 0 (-b) w 0 (-b) (by simp)
    · exact stepF 0 w (-b) 0 (-w) (-b) (by simp)
    · exact stepF (-w) 0 (-b) (-w) 0 (-b) (by simp)
    · exact stepF 0 (-w) (-b) 0 w (-b) (by simp)
    · exact stepF z z (-a) z (-z) (-a) (by simp)
    · exact stepF (-z) z (-a) (-z) (-z) (-a) (by simp)
    · exact stepF (-z) (-z) (-a) (-z) z (-a) (by simp)
    · exact stepF z (-z) (-a) z z (-a) (by simp)

end Thomson18.Generators
