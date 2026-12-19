import T18.Stationary
import T18.HeightDefs

/-! A height variation whose tangent velocity at a meridian point has
the prescribed vertical component. -/
noncomputable section
namespace Thomson18.Gap
open scoped RealInnerProductSpace
open Finset

open Filter
open scoped Topology

theorem deriv_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {v : E} (h : HasDerivAt g v 0) (T : E →L[ℝ] Point) :
    HasDerivAt (fun t => T (g t)) (T v) 0 :=
  ((hasDerivAt_const (0:ℝ) T).clm_apply h).congr_deriv (by simp)

private theorem deriv_coords {g : ℝ → Point} {v : Point}
    (h : ∀ k : Fin 3, HasDerivAt (fun t => g t k) (v k) 0) :
    HasDerivAt g v 0 :=
  let f : ℝ → Fin 3 → ℝ := fun t => (g t).ofLp
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  deriv_map (g := f) (v := v.ofLp) (hasDerivAt_pi.mpr h) T

def meridian (z : ℝ) : Point := !₂[Real.sqrt (1-z^2), 0, z]

theorem deriv_meridian {g : ℝ → ℝ} {v : Point}
    (hg : HasDerivAt g (v 2) 0)
    (hpos : 0 < 1-(g 0)^2) (hy : v 1 = 0)
    (ht : ⟪meridian (g 0), v⟫ = 0) :
    HasDerivAt (fun t => meridian (g t)) v 0 :=
  let ht' : Real.sqrt (1-(g 0)^2) * v 0 + g 0 * v 2 = 0 := by
    simpa [meridian, PiLp.inner_apply, Fin.sum_univ_three, mul_comm] using ht
  let hu := Real.sqrt_pos.mpr hpos
  let ht'' : -((↑(2:ℕ) : ℝ) * g 0 ^ (2-1 : ℕ) * v 2) / (2*Real.sqrt (1-(g 0)^2)) = v 0 :=
    (div_eq_iff (by positivity)).mpr (by push_cast; nlinarith only [ht'])
  let hx : HasDerivAt (fun t => Real.sqrt (1-(g t)^2)) (v 0) 0 :=
    (((hg.pow 2).const_sub (1:ℝ)).sqrt hpos.ne').congr_deriv ht''
  let hz : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (v 1) 0 :=
    (hasDerivAt_const 0 (0:ℝ)).congr_deriv hy.symm
  deriv_coords fun k => by fin_cases k <;> [exact hx; exact hz; exact hg]

def line (p : ℝ × ℝ) (u v t : ℝ) : ℝ × ℝ := (p.1 + t*u, -(-p.2 + t*v))

theorem line_zero (p : ℝ × ℝ) (u v : ℝ) : line p u v 0 = p := by simp [line]

theorem interior_K {p : ℝ × ℝ} (hp : Height.K p) :
    (675/1000 < p.1 ∧ p.1 < 676/1000) ∧ (203/1000 < p.2 ∧ p.2 < 204/1000) :=
  let ha := abs_le.mp hp.1
  let hb := abs_le.mp hp.2
  by
    norm_num [Height.m, Height.R] at ha hb ⊢
    exact ⟨⟨by linarith only [ha.1], by linarith only [ha.2]⟩,
       ⟨by linarith only [hb.1], by linarith only [hb.2]⟩⟩

theorem line_mem_J {p : ℝ × ℝ} (hp : Height.K p) (u v : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Height.J (line p u v t) :=
  let ha := (interior_K hp).1
  let hb := (interior_K hp).2
  let hf : ContinuousAt (line p u v) 0 := by unfold line; fun_prop
  let h₁ : Tendsto (fun t => (line p u v t).1) (𝓝 0) (𝓝 p.1) := by
    simpa only [line_zero] using hf.fst.tendsto
  let h₂ : Tendsto (fun t => (line p u v t).2) (𝓝 0) (𝓝 p.2) := by
    simpa only [line_zero] using hf.snd.tendsto
  let a : ∀ᶠ t in 𝓝 (0:ℝ), (line p u v t).1 ∈ Set.Ioo (675/1000) (676/1000) :=
    h₁.eventually (Ioo_mem_nhds ha.1 ha.2)
  let b : ∀ᶠ t in 𝓝 (0:ℝ), (line p u v t).2 ∈ Set.Ioo (203/1000) (204/1000) :=
    h₂.eventually (Ioo_mem_nhds hb.1 hb.2)
  (a.and b).mono fun _ h =>
    ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩

theorem line_min {p : ℝ × ℝ} (hp : Height.K p)
    (hm : ∀ q, Height.J q → p ≠ q → Height.f p < Height.f q) (u v : ℝ) :
    IsLocalMin (fun t => Height.f (line p u v t)) 0 :=
  (line_mem_J hp u v).mono fun t ht =>
    (congrArg Height.f (line_zero p u v)).trans_le
      ((eq_or_ne p (line p u v t)).elim
        (fun e => (congrArg Height.f e).le) (fun h => (hm _ ht h).le))

end Thomson18.Gap

