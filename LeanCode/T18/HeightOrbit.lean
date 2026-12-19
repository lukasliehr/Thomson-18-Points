import T18.HeightDefs

/-! Group the 153 unordered pairs by the layers and the integer dot product
of their two horizontal directions. The census is checked as a permutation. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Thomson18.Height
namespace Orbit
def layer : Label → ℕ := ![0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5]
def dx : Label → ℤ := ![0, 0, 1, 0, -1, 0, 1, -1, -1, 1, 1, 0, -1, 0, 1, -1, -1, 1]
def dy : Label → ℤ := ![0, 0, 0, 1, 0, -1, 1, 1, -1, -1, 0, 1, 0, -1, 1, 1, -1, -1]

def z (p : (ℝ × ℝ)) : ℕ → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => p.1
  | 3 => p.2
  | 4 => -p.2
  | _ => -p.1

def r (p : (ℝ × ℝ)) : ℕ → ℝ
  | 0 | 1 => 0
  | 2 => √(1 - p.1^2)
  | 3 => √((1 - p.2^2)/2)
  | 4 => √(1 - p.2^2)
  | _ => √((1 - p.1^2)/2)

def X (p : (ℝ × ℝ)) := rings p.1 p.2

theorem repr_X (p : (ℝ × ℝ)) (i : Label) :
    X p i = !₂[r p (layer i) * dx i, r p (layer i) * dy i, z p (layer i)] := by
  fin_cases i <;> norm_num [X, rings, r, z, layer, dx, dy]

abbrev Code := ℕ × ℕ × ℤ
def code (ij : Label × Label) : Code :=
  (layer ij.1, layer ij.2, dx ij.1 * dx ij.2 + dy ij.1 * dy ij.2)

def dot (p : (ℝ × ℝ)) (c : Code) :=
  z p c.1 * z p c.2.1 + (c.2.2 : ℝ) * (r p c.1 * r p c.2.1)

def cost (p : (ℝ × ℝ)) (c : Code) : ℝ := (√(2 - 2 * dot p c))⁻¹

theorem gram (p : (ℝ × ℝ)) (i j : Label) :
    ⟪X p i, X p j⟫ = dot p (code (i,j)) := by
  simp [repr_X, PiLp.inner_apply, Fin.sum_univ_three, code, dot]
  ring

set_option maxHeartbeats 3000000 in
theorem unit (p : (ℝ × ℝ)) (hp : J p) (i : Label) : ‖X p i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, gram]
  have ha : 0 ≤ 1 - p.1^2 := by nlinarith [hp.1.1, hp.1.2]
  have hb : 0 ≤ 1 - p.2^2 := by nlinarith [hp.2.1, hp.2.2]
  fin_cases i <;> norm_num [dot,code,dx,dy,z,r,layer, -Real.sqrt_div, -Real.sqrt_div'] <;>
    linarith only [Real.sq_sqrt ha, Real.sq_sqrt (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2)),
      Real.sq_sqrt hb, Real.sq_sqrt (div_nonneg hb (by norm_num : (0:ℝ) ≤ 2))]

theorem inverse (p : (ℝ × ℝ)) (hp : J p) (i j : Label) :
    ‖X p i - X p j‖⁻¹ = cost p (code (i,j)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, unit p hp, unit p hp, gram]
  simp only [cost, show ∀ x : ℝ, 1 ^ 2 - 2*x + 1 ^ 2 = 2 - 2*x from fun x => by ring]

def pairs : List (Label × Label) :=
  ((List.finRange 18).product (List.finRange 18)).filter (fun ij => ij.1 < ij.2)

def census : List Code :=
    [] ++
    List.replicate 1 (0, 1, 0) ++
    List.replicate 4 (0, 2, 0) ++
    List.replicate 4 (0, 3, 0) ++
    List.replicate 4 (0, 4, 0) ++
    List.replicate 4 (0, 5, 0) ++
    List.replicate 4 (1, 2, 0) ++
    List.replicate 4 (1, 3, 0) ++
    List.replicate 4 (1, 4, 0) ++
    List.replicate 4 (1, 5, 0) ++
    List.replicate 4 (2, 2, 0) ++
    List.replicate 2 (2, 2, -1) ++
    List.replicate 8 (2, 3, 1) ++
    List.replicate 8 (2, 3, -1) ++
    List.replicate 4 (2, 4, 1) ++
    List.replicate 8 (2, 4, 0) ++
    List.replicate 4 (2, 4, -1) ++
    List.replicate 8 (2, 5, 1) ++
    List.replicate 8 (2, 5, -1) ++
    List.replicate 4 (3, 3, 0) ++
    List.replicate 2 (3, 3, -2) ++
    List.replicate 8 (3, 4, 1) ++
    List.replicate 8 (3, 4, -1) ++
    List.replicate 4 (3, 5, 2) ++
    List.replicate 8 (3, 5, 0) ++
    List.replicate 4 (3, 5, -2) ++
    List.replicate 4 (4, 4, 0) ++
    List.replicate 2 (4, 4, -1) ++
    List.replicate 8 (4, 5, 1) ++
    List.replicate 8 (4, 5, -1) ++
    List.replicate 4 (5, 5, 0) ++
    List.replicate 2 (5, 5, -2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem census_eq : (pairs.map code).Perm census := by decide +kernel

theorem pairs_nodup : pairs.Nodup :=
  List.Nodup.filter _ ((List.nodup_finRange 18).product (List.nodup_finRange 18))

theorem pairs_set : pairs.toFinset =
    Finset.univ.filter (fun ij : Label × Label => ij.1 < ij.2) := by
  ext ⟨i,j⟩
  simp [pairs]

theorem restricted_energy (p : (ℝ × ℝ)) (hp : J p) :
    (census.map (cost p)).sum = f p := by
  rw [← (census_eq.map (cost p)).sum_eq, List.map_map, ← List.sum_toFinset _ pairs_nodup,
      pairs_set, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Function.comp_apply, ← inverse p hp]
  rfl

end Orbit
end Thomson18.Height
