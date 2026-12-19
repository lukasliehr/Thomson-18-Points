import T18.GraphBoundsCheb
noncomputable section
namespace Thomson18.Crossing.Price
open Finset CAP.Wsos CAP.UniPos
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
set_option Elab.async false

def leftA : Kind → Bool
  | .ordinary => false
  | _ => true

def rightA : Kind → Bool
  | .side | .diagonal => true
  | _ => false

def budget (p : Kind) (t : ℝ) :=
  1 + (1+t)/2 * (actor (leftA p) p t + actor (rightA p) p t)

theorem kind_symm : ∀ i j, kind i j = kind j i := by decide +kernel

theorem classes : ∀ i j : Label,
    (marked i = leftA (kind i j) ∧ marked j = rightA (kind i j)) ∨
    (marked j = leftA (kind i j) ∧ marked i = rightA (kind i j)) := by decide +kernel

theorem bill_eq (i j : Label) (t : ℝ) : bill i j t = budget (kind i j) t :=
  (classes i j).elim
    (fun e => by simp only [bill,budget,weight,kind_symm j i,e.1,e.2])
    (fun e => by simp only [bill,budget,weight,kind_symm j i,e.1,e.2,add_comm])

def OnClass (p : Kind) : Prop :=
  ∀ t ∈ interval p,
    let r := chord t
    r * radial p t ≤ budget p t ∧
    r^3 * (cube p t - err p) ≤ 1 ∧ 1 ≤ r^3 * (cube p t + err p)

theorem chord_sq {p : Kind} {t : ℝ} (ht : t ∈ interval p) : chord t ^ 2 = 2-2*t :=
  have h : hi p ≤ 1 := by cases p <;> norm_num [hi]
  Real.sq_sqrt (by linarith only [ht.2,h])

theorem on_class {p : Kind} {l h : ℝ} (hlo : l^2 ≤ 2-2*hi p)
    (hhi : 2-2*lo p ≤ h^2) (hh : 0 ≤ h)
    (a : ∀ r : ℝ, l ≤ r → r ≤ h → 0 ≤ budget p (1-r^2/2) - r * radial p (1-r^2/2))
    (b : ∀ r : ℝ, l ≤ r → r ≤ h → 0 ≤ 1-r^3*(cube p (1-r^2/2) - err p))
    (c : ∀ r : ℝ, l ≤ r → r ≤ h → 0 ≤ r^3*(cube p (1-r^2/2) + err p) - 1) :
    OnClass p :=
  fun t ht =>
    have h₁ : l ≤ chord t := le_of_sq_le_sq (by linarith only [hlo,chord_sq ht,ht.2]) (Real.sqrt_nonneg _)
    have h₂ : chord t ≤ h := le_of_sq_le_sq (by linarith only [hhi,chord_sq ht,ht.1]) hh
    have he : 1 - chord t^2/2 = t := by linarith only [chord_sq ht]
    ⟨by simpa only [he] using sub_nonneg.mp (a _ h₁ h₂),
     by simpa only [he] using sub_nonneg.mp (b _ h₁ h₂),
     by simpa only [he] using sub_nonneg.mp (c _ h₁ h₂)⟩

end Thomson18.Crossing.Price
