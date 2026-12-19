import T18.GraphBoundsMarkedDomain
import T18.GraphBoundsMarkedSwap

/-! The signed single-integer evaluator and the transposed Gram evaluation
also work for a pair consisting of a slack and its determinant guard. -/
namespace Thomson18.Marked.Special.Exterior
noncomputable section
open Crossing Box12 Box12.Code
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

def changed (D : Endpoint) (p : Trial) (alt : Bool) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  let c := p.endp alt
  Swap.outer D + Cache.correction D p.a p.b c + R.divide (R.nat 816 * dyad D.tau) 16 +
    dyad D.opening * (tab p.b y*(z-x*y)+tab c z*(y-x*z)+
      tab p.a x*R.divide (R.nat 1-x^2) 8) -
    R.divide (p.a.eps+p.b.eps+c.eps) 16 +
    dyad D.charge * (R.nat 1-R.divide (R.nat D.common) 16) -
    R.nat 2*extRe D x y z - R.nat 2*extRe D x z y - p.cost.poly x - dyad D.charge

def leftSwap (i j : Fin 19) (p q : Trial) (alt : Bool) :=
  combine i j (changed (endpoint i) p alt) (changed (endpoint j) q alt)

def bothSwap (i j : Fin 19) (p q : Trial) (alt s : Bool) :=
  let δ := determinant (R.onevar 0) (R.onevar 1) (R.onevar 2)
  let u := R.nat (k i)*δ+R.nat (m i)
  let a := R.nat 2*R.nat (l i)*u
  let b := u^2 + R.nat (l i)^2*δ
  a * leftSwap i j p q alt + b * combine i j (secondCode (endpoint i) p alt s)
    (secondCode (endpoint j) q alt s)

theorem changed_eq (i : Fin 19) (p : Trial) (alt : Bool) (x y z : ℝ) :
    (changed (endpoint i) p alt).val x y z = (firstCode (endpoint i) p alt).val x y z := by
  simp only [changed,firstCode,total,R.val_add,R.val_sub,Swap.outer_eq]

theorem leftSwap_eq (i j : Fin 19) (p q : Trial) (alt : Bool) (x y z : ℝ) :
    (leftSwap i j p q alt).val x y z = (poly i j p q alt).val x y z := by
  simp only [leftSwap,poly,combine_val,changed_eq]

theorem bothSwap_eq (i j : Fin 19) (p q : Trial) (alt s : Bool) (x y z : ℝ) :
    (bothSwap i j p q alt s).val x y z = (both i j p q alt s).val x y z := by
  simp only [bothSwap,both,R.val_add,R.val_mul,leftSwap_eq]

def efficient (i j : Fin 19) (alt : Bool) (n : ℕ) (a c : R) (g : Bern.Cut) :=
  let K := box i j alt n
  let b := reject a
  Swap.fit K a c && Fast.fit K b &&
    Bern.check K (Fast.packed K c) (Fast.packed K b) g

theorem efficient_sound {i j : Fin 19} {alt : Bool} {n : ℕ} {a c : R} {g : Bern.Cut}
    (he : ∀ x y z, c.val x y z = a.val x y z) (h : efficient i j alt n a c g = true) :
    test i j alt n a g = true := by
  simp only [efficient,Bool.and_eq_true] at h
  obtain ⟨hf,hv⟩ := Swap.fit_eq he h.1.1
  have hg := h.2
  rw [hv] at hg
  simp only [test,Fast.payload_eq,Fast.fit_sound hf,Fast.fit_sound h.1.2,hg,Bool.and_self]

#print axioms efficient_sound
end
end Thomson18.Marked.Special.Exterior
