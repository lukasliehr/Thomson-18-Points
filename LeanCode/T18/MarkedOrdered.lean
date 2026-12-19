import T18.MarkedReduced

/-! Permutation reductions used by the two polynomial verifiers. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

private theorem q_symm (u v w : ℝ) : ∀ n, Zonal.Q n u v w = Zonal.Q n v u w
  | 0 => rfl
  | 1 => by simp [Zonal.Q, mul_comm]
  | n+2 => by
    rw [Zonal.Q_step, Zonal.Q_step, q_symm u v w n, q_symm u v w (n+1),
      mul_comm u v, mul_comm (1-u^2) (1-v^2)]

private theorem root_symm (r : Fin 19) (u v w : ℝ) : root r u v w = root r v u w :=
  let he : ∀ k, kernels r k u v w = kernels r k v u w := fun k => by
    rw [kernels, kernels, bil_symm, q_symm]
  by simp only [root, he, add_comm]

private theorem L12 (r : Fin 19) (u v w : ℝ) : L r u v w = L r v u w := by
  rw [L,L,root_symm r u v w]
  ring

private theorem L23 (r : Fin 19) (u v w : ℝ) : L r u v w = L r u w v := by
  rw [L,L,root_symm r v w u]
  ring

private theorem det12 (u v w : ℝ) : det u v w = det v u w := by unfold det; ring
private theorem det23 (u v w : ℝ) : det u v w = det u w v := by unfold det; ring

theorem special_symm (r : Fin 19) (t u v σ c : ℝ) :
    Lstar r t u v σ c = Lstar r t v u σ c := by
  simp only [Lstar, normalScalar, det12 u v t, L23 r t u v, correctionVal, bonus]
  ring

/-- Only sorted chord lengths, equivalently descending products, are needed. -/
def SortedTest : Prop :=
  ∀ r u v w, Interval u → Interval v → Interval w → 0 ≤ det u v w →
    v ≤ u → w ≤ v → 0 ≤ L r u v w

theorem ordinary_of_sorted (h : SortedTest) : OrdinaryTest := fun r =>
  let P := fun u v w => Interval u → Interval v → Interval w → 0 ≤ det u v w → 0 ≤ L r u v w
  let pass : ∀ u v w, v ≤ u → w ≤ v → P u v w :=
    fun u v w huv hvw hu hv hw hd => h r u v w hu hv hw hd huv hvw
  let xy : ∀ {u v w}, P v u w → P u v w :=
    fun {u v w} e hu hv hw hd => (e hv hu hw (hd.trans_eq (det12 u v w))).trans_eq (L12 r v u w)
  let yz : ∀ {u v w}, P u w v → P u v w :=
    fun {u v w} e hu hv hw hd => (e hu hw hv (hd.trans_eq (det23 u v w))).trans_eq (L23 r u w v)
  let insert : ∀ u v w, v ≤ u → P u v w := fun u v w huv =>
    (le_total w v).elim (pass u v w huv) fun hvw =>
      yz ((le_total w u).elim (fun hwu => pass u w v hwu hvw)
        (fun huw => xy (pass w u v huw huv)))
  fun u v w => (le_total v u).elim (insert u v w) (fun h => xy (insert v u w h))

/-- Exactly the two domains used by marked.py, including their closed overlaps. -/
def Cases (m : ℕ) (u v σ c : ℝ) : Prop :=
  (m = 1 ∧ c = 1 ∧ 37/100 ≤ u ∧ 37/100 ≤ v ∧ σ = 1) ∨
  (c = 0 ∧ u ≤ 37/100 ∧ (σ = -1 ∨ σ = 1))

def BandTest : Prop :=
  ∀ m p q, Adjacent m p q → ∀ t u v σ c : ℝ, t₀ p ≤ t → t ≤ t₀ q →
    Interval u → Interval v → 0 ≤ det u v t → Cases m u v σ c →
      0 ≤ blend p q t (Lstar p t u v σ c) (Lstar q t u v σ c)

theorem special_of_bands (h : BandTest) : SpecialTest :=
  fun m p q he t u v σ c hl hr hu hv hd hc =>
    let normal := h m p q he t u v σ c hl hr hu hv hd
    hc.elim (fun h₁ => normal (Or.inl h₁)) fun h₂ =>
      h₂.2.1.elim (fun le => normal (Or.inr ⟨h₂.1,le,h₂.2.2⟩)) fun le =>
        let swapped := h m p q he t v u σ c hl hr hv hu (hd.trans_eq (det12 u v t))
          (Or.inr ⟨h₂.1,le,h₂.2.2⟩)
        by simpa only [special_symm p t v u, special_symm q t v u] using swapped

theorem signTests_of_domains (ho : SortedTest) (hm : BandTest) : SignTests :=
  signTests_of_scalars (ordinary_of_sorted ho) (special_of_bands hm)
end
end Thomson18.Marked

