import T18.GraphBoundsMarkedDataA

/-! Each inverse-cube table depends only on the axis interval. Only the
numerator and radial lower estimate change with the endpoint. -/
noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
set_option Elab.async false

def radial (m : Model) (p : Patch) (g : Patch.Tests) :=
  let t := R.onevar 0
  let u := p.arg t
  let v := R.nat 2 - R.nat 2*u
  let f := m.f.poly u
  let n := R.nat 1 - (R.nat 1+u)*f
  let j := R.nat 16*p.a.poly t + R.nat 2*m.s.poly u
  p.present && Uni.verified 1400 n g.num && Uni.verified 1400 (n^2-v*j^2) g.lower

def cubeTail (p : Patch) (g : Patch.Tests) :=
  let t := R.onevar 0
  let v := R.nat 2 - R.nat 2*p.arg t
  let d := p.d.poly t
  Uni.verified 1400 (d+p.eps) g.pos &&
    Uni.verified 1400 (R.nat 1 - v^3*(d-p.eps)^2) g.lo &&
    Uni.verified 1400 (v^3*(d+p.eps)^2 - R.nat 1) g.hi

theorem reuse {p : Patch} {g : Patch.Tests} {m : Model}
    (h : radial m p g = true) (k : cubeTail p g = true) : Patch.signs m p g = true := by
  simp only [Patch.signs,radial,cubeTail,Bool.and_eq_true] at h k ⊢
  exact ⟨⟨⟨h,k.1.1⟩,k.1.2⟩,k.2⟩

theorem upperShared : cubeTail E8.patch E8.proofs = true := by
  have h := E8.patch_ok
  simp only [Patch.signs,cubeTail,Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.2,h.1.2⟩,h.2⟩

theorem lowerShared : cubeTail P5.lowerPanel P5.lowerPanelProofs = true := by decide +kernel

#print axioms upperShared
#print axioms lowerShared
end Thomson18.Marked.Special.Exterior
