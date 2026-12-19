import T18.MarkedScalar

/-! The scalar contributions of the two appended columns, evaluated at
the actual product of the anchors. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

open Labelled

def rad (t : ℝ) := Real.sqrt (1-t^2)

def extraRow (r : Fin 19) (k : Fin 13) (t : ℝ) (z : Ix k) : ℂ :=
  let w := (d₀ r * rad t)^k.val
  if z.val = 13-k.val then -(w:ℂ) else if z.val = 13-k.val+1 then -(w:ℂ) * Complex.I else 0

def topRow (k : Fin 13) (u : ℝ) (q : ℂ) (z : Ix k) : ℂ :=
  (basis k u z : ℂ) * q^k.val

def extended (r : Fin 19) (k : Fin 13) (t : ℝ) (v : Ix k → ℂ) :=
  bil r k (fun z => (extraRow r k t z).re) (fun z => (v z).re) +
  bil r k (fun z => (extraRow r k t z).im) (fun z => (v z).im)

def linear (r : Fin 19) (t u : ℝ) (q : ℂ) :=
  ∑ k, extended r k t (topRow k u q)

def constant (r : Fin 19) (t : ℝ) := ∑ k, extended r k t (extraRow r k t)

def direction (t u v z : ℝ) : ℂ := ⟨(v-t*u)/rad t,z⟩

def bonus (r : Fin 19) (t u v z : ℝ) : ℝ :=
  -(2*linear r t u (direction t u v z) + 2*linear r t v (direction t v u z)) -
  (4*linear r t t ⟨rad t,0⟩ + 2*constant r t)/16

theorem extra_entry (r : Fin 19) (Y : Configuration) (a b : Label) (θ : Angle)
    {i : Label} (hi : i = a ∨ i = b) (k : Fin 13) (x : Ix k) :
    feature r Y a b θ i i k x = extraRow r k ⟪Y a,Y b⟫ x := by
  simp only [feature, if_true, hi, extraRow, rad]

theorem self_entry (r : Fin 19) (Y : Configuration) (a b : Label) (θ : Angle)
    {i : Label} (hi : i = a ∨ i = b) :
    full r Y a b θ i i i = constant r ⟪Y a,Y b⟫ := by
  simp only [full, angular, extra_entry r Y a b θ hi, constant, extended,
    (force_coincident Y (weights r Y) i i).1, add_zero]

theorem cross_entry (r : Fin 19) (Y : Configuration) (a b : Label) (θ : Angle)
    {i j : Label} (hi : i = a ∨ i = b) (hij : i ≠ j) :
    incidence (full r Y a b θ) i j = 2 * linear r ⟪Y a,Y b⟫ ⟪Y i,Y j⟫ (θ i j) :=
  let he : full r Y a b θ i i j = linear r ⟪Y a,Y b⟫ ⟪Y i,Y j⟫ (θ i j) := by
    simp only [full, angular, extra_entry r Y a b θ hi, top_feature r Y a b θ hij,
      linear, extended, topRow, (force_coincident Y (weights r Y) i j).1, add_zero]
  by rw [incidence, full_symm r Y a b θ i j i, he, two_mul]

theorem mutual_phase {Y : Configuration} (hy : Admissible Y) (n : Point)
    {a b : Label} (hd : 0 < dt Y a b) (hn : ⟪n,Y b⟫ = 0) :
    anchorAngle Y n a b b = ⟨rad ⟪Y a,Y b⟫,0⟩ :=
  let hc : ⟪Y b,Y b⟫ = 1 := by simp [hy.2]
  let e : (⟪Y b,Y b⟫-⟪Y a,Y b⟫*⟪Y a,Y b⟫)/dt Y a b = dt Y a b :=
    (div_eq_iff hd.ne').mpr (by rw [hc,← sq,← sq,dt_sq hy])
  by rw [anchorAngle, e, hn]; rfl

theorem bonus_eq (r : Fin 19) {Y : Configuration} (hy : Admissible Y)
    {a b k : Label} (hd : 0 < dt Y a b) (h : a ≠ b) (hk : k ∈ rest a b) :
    augmentation (full r Y a b (phases Y hy a b)) a b k =
      bonus r ⟪Y a,Y b⟫ ⟪Y a,Y k⟫ ⟪Y b,Y k⟫ ⟪orient Y a b,Y k⟫ :=
  let θ := phases Y hy a b
  let t := ⟪Y a,Y b⟫
  let u := ⟪Y a,Y k⟫
  let v := ⟪Y b,Y k⟫
  let z := ⟪orient Y a b,Y k⟫
  let h₁ : θ a k = direction t u v z := by simp only [θ,phases,if_true]; rfl
  let h₂ : θ b k = direction t v u z := by
    simp only [θ,phases,if_neg h.symm,if_true,anchorAngle,
      real_inner_comm (Y a) (Y b), dt_rev Y a b]
    rfl
  let hn := orient_orth Y a b
  let h₃ : θ a b = ⟨rad t,0⟩ := by
    simpa only [θ,phases,if_true,t] using mutual_phase hy (orient Y a b) hd hn.2
  let h₄ : θ b a = ⟨rad t,0⟩ := by
    simpa only [θ,phases,if_neg h.symm,if_true,t,real_inner_comm (Y a) (Y b)] using
      mutual_phase hy (orient Y a b) (hd.trans_eq (dt_rev Y a b).symm) hn.1
  let ha : a = a ∨ a = b := Or.inl rfl
  let hb : b = a ∨ b = b := Or.inr rfl
  let he := mem_rest.mp hk
  by
    rw [augmentation, cross_entry r Y a b θ ha he.1, cross_entry r Y a b θ hb he.2,
      cross_entry r Y a b θ ha h, cross_entry r Y a b θ hb h.symm,
      self_entry r Y a b θ ha, self_entry r Y a b θ hb, h₁, h₂, h₃, h₄,
      real_inner_comm (Y a) (Y b), bonus]
    ring
end
end Thomson18.Marked

