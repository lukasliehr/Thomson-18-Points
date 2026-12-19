import T18.MarkedBoxRepresentation
import T18.MarkedBoxUni

/-! Five univariate sign checks per interval. The force and diagonal
tables are compared once with the actual Chebyshev, Legendre and
Gram circuits on all real arguments. -/
namespace Thomson18.Marked.Box12
open CAP CAP.UniPos Thomson18.Crossing
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

def Uni.ProofData.eval (p : Uni.ProofData) (t : ℝ) := pEvalG p.cfg p.data t / p.d

structure Model where
  f : Uni.ProofData
  s : Uni.ProofData

def Model.test (D : Endpoint) (m : Model) : Bool :=
  let u := R.onevar 0
  Nat.blt 0 m.f.d && Nat.blt 0 m.s.d &&
    Uni.same 1024 (Code.fPoly D u) (m.f.poly u) &&
    Uni.same 1024 (Code.sigma D u) (m.s.poly u)

theorem Model.values {m : Model} {r : Fin 19} (h : m.test (endpoint r) = true)
    (u : R) (x y z : ℝ) :
    (m.f.poly u).val x y z = F r (u.val x y z) ∧
    (m.s.poly u).val x y z = legVal r (u.val x y z) + diag r (u.val x y z) := by
  simp only [Model.test,Bool.and_eq_true,Nat.blt_eq] at h
  let t := u.val x y z
  have hf := Uni.same_sound h.1.2 t
  have hs := Uni.same_sound h.2 t
  rw [Code.fPoly_val,Uni.poly_val _ h.1.1.1,R.val_var] at hf
  rw [Code.sigma_val,Uni.poly_val _ h.1.1.2,R.val_var] at hs
  rw [Uni.poly_val _ h.1.1.1,Uni.poly_val _ h.1.1.2]
  exact ⟨hf.symm,hs.symm⟩

structure Patch where
  lo : ℤ
  width : ℕ
  a : Uni.ProofData
  d : Uni.ProofData
  exp : ℕ

namespace Patch

def coord (p : Patch) (t : ℝ) := ((p.lo:ℝ)+p.width*t)/1000
def arg (p : Patch) (t : R) := R.divide (R.int p.lo + R.nat p.width * t) 1000
def eps (p : Patch) := R.divide (R.nat 1) (2^p.exp)
def sample (p : Patch) (t : ℝ) : Entry := ⟨p.a.eval t,p.d.eval t,1/2^p.exp⟩
def present (p : Patch) := Nat.blt 0 p.a.d && Nat.blt 0 p.d.d

theorem arg_val (p : Patch) (t : R) (x y z : ℝ) :
    (p.arg t).val x y z = p.coord (t.val x y z) := by
  simp only [arg,R.val_div _ _ (by decide : 0 < 1000),R.val_add,R.val_int,R.val_mul,
    R.val_nat,Nat.cast_ofNat,coord]

theorem eps_val (p : Patch) (x y z : ℝ) :
    p.eps.val x y z = 1/2^p.exp := by
  simp only [eps,R.val_div _ _ (by positivity : 0 < 2^p.exp),R.val_nat,Nat.cast_one,
    Nat.cast_pow,Nat.cast_ofNat]

structure Tests where
  num : Uni.ProofData
  lower : Uni.ProofData
  pos : Uni.ProofData
  lo : Uni.ProofData
  hi : Uni.ProofData

def signs (m : Model) (p : Patch) (g : Tests) :=
  let t := R.onevar 0
  let u := p.arg t
  let v := R.nat 2 - R.nat 2*u
  let f := m.f.poly u
  let n := R.nat 1 - (R.nat 1+u)*f
  let j := R.nat 16*p.a.poly t + R.nat 2*m.s.poly u
  let d := p.d.poly t
  p.present && Uni.verified 1400 n g.num &&
    Uni.verified 1400 (n^2-v*j^2) g.lower &&
    Uni.verified 1400 (d+p.eps) g.pos &&
    Uni.verified 1400 (R.nat 1 - v^3*(d-p.eps)^2) g.lo &&
    Uni.verified 1400 (v^3*(d+p.eps)^2 - R.nat 1) g.hi

theorem valid {m : Model} {r : Fin 19} (hm : m.test (endpoint r) = true)
    {p : Patch} {g : Tests} (h : signs m p g = true) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Valid r (p.coord t) (p.sample t) := by
  simp only [signs,present,Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,hd⟩,hn⟩,hl⟩,hp⟩,ho⟩,hi⟩ := h
  obtain ⟨ef,es⟩ := Model.values hm (p.arg (R.onevar 0)) t t t
  have h₁ := Uni.verified_sound hn ht hu
  have h₂ := Uni.verified_sound hl ht hu
  have h₃ := Uni.verified_sound hp ht hu
  have h₄ := Uni.verified_sound ho ht hu
  have h₅ := Uni.verified_sound hi ht hu
  simp only [R.val_sub,R.val_pow,R.val_add,R.val_mul,R.val_nat,Nat.cast_one,Nat.cast_ofNat,
    ef,es,Uni.poly_val _ ha,Uni.poly_val _ hd,arg_val,eps_val,R.val_var] at h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,sub_nonneg.mp h₂,h₃,sub_nonneg.mp h₄,sub_nonneg.mp h₅⟩

end Patch
#print axioms Patch.valid
end
end Thomson18.Marked.Box12
