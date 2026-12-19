import T18.GraphBoundsPoleRaw
noncomputable section
namespace Thomson18.Crossing.Star
open Finset CAP.Wsos CAP.ThreePoint
open scoped RealInnerProductSpace

open Price (poly mag)

def lo (d : Bool) (p : Fin 3) : ℝ := if d = true ∧ p = 0 then 0.37 else -1
def hi (d : Bool) (p : Fin 3) : ℝ := if d = false ∧ p = 1 then 0.37 else 0.744
def interval (d : Bool) (p : Fin 3) := Set.Icc (lo d p) (hi d p)
def coord (x : ℝ) := (2*x + 1 - 0.744)/(1+0.744)
def narrow (d : Bool) (p : Fin 3) (u : ℝ) :=
  (2*u - hi d p - lo d p)/(hi d p - lo d p)

def lin (d : Bool) (i j : Label) : List ℤ :=
  if i = 0 then (if pair d i j = 0 then linR d else linO d)
  else if j = 0 then linW d else linS d
def weight (d : Bool) (i j : Label) (t : ℝ) := -poly (lin d i j) (coord t)
def action (d : Bool) (Y : Configuration) (i j : Label) := weight d i j ⟪Y i,Y j⟫
def cube (d : Bool) (t : ℝ) := poly (invCoef d) (coord t)
def err (d : Bool) := (invErr d : ℝ) / 2^48
def radial (d : Bool) (p : Fin 3) (t : ℝ) :=
  poly (radCoef d p) (coord t) - (radErr d p : ℝ) / 2^48

def bill (d : Bool) (p : Fin 3) (t : ℝ) :=
  let a := if p = 0 then linR d else if p = 1 then linO d else linS d
  let b := if p = 2 then linS d else linW d
  1 - (1+t)/2 * (poly a (coord t) + poly b (coord t))

def factor (d : Bool) (i : Label) (m : Fin 11) : Matrix (Fin 12) (Fin 12) ℤ :=
  fun a b => Price.entry (if i = 0 then rootsP d m else rootsO d m) (12*a.val+b.val)

def flag (d : Bool) (i j : Label) : Bool :=
  if i = 0 then pair d i j == 0 else j == 0

def width (i : Label) (m : Fin 11) := (if i = 0 then 10 else 11) - m.val

def row (d : Bool) (i j : Label) (m : Fin 11) (t : ℝ) (a : Fin 12) :=
  if i = j then 0 else
  if a.val < width i m then tV (coord t) a.val
  else if m.val ≤ 3 ∧ a.val = width i m ∧ flag d i j then 1 else 0

def term (d : Bool) (i j h : Label) (k : Fin 11) (u v w : ℝ) :=
  (∑ b, ∑ a, row d i j k u a * Labelled.gram (factor d i k) 48 a b * row d i h k v b) *
    Zonal.Q k.val u v w

def kernel (d : Bool) (i j h : Label) (u v w : ℝ) := ∑ k, term d i j h k u v w
def roots (d : Bool) (Y : Configuration) (i j h : Label) :=
  kernel d i j h ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫

theorem positive_term (d : Bool) {Y : Configuration} (ha : Admissible Y) (i : Label) (k : Fin 11) :
    0 ≤ ∑ j, ∑ h, term d i j h k ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ :=
  let M : Matrix Label (Fin 12) ℝ := fun j b => row d i j k ⟪Y i,Y j⟫ b
  have hp := (Labelled.gram_psd (factor d i k) 48).mul_mul_conjTranspose_same M
  have he (j h : Label) :
      (M * Labelled.gram (factor d i k) 48 * M.conjTranspose) j h *
        Zonal.Q k.val ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ =
        term d i j h k ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ := by
    rw [Matrix.mul_apply,term]
    exact congrArg (· * _) (sum_congr rfl fun b _ => by
      rw [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,sum_mul])
  by simpa only [he] using Labelled.at_root ha i hp k.val

theorem roots_nonneg (d : Bool) {Y : Configuration} (ha : Admissible Y) (i : Label) :
    0 ≤ ∑ j, ∑ h, roots d Y i j h :=
  calc
    0 ≤ ∑ k, ∑ j, ∑ h, term d i j h k ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ :=
      sum_nonneg fun k _ => positive_term d ha i k
    _ = ∑ j, ∑ k, ∑ h, term d i j h k ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem roots_coin (d : Bool) (Y : Configuration) (i j : Label) :
    roots d Y i i j = 0 ∧ roots d Y i j i = 0 := by
  simp [roots,kernel,term,row]

theorem roots_diag (d : Bool) {Y : Configuration} (ha : Admissible Y) (i j : Label) :
    roots d Y i j j = kernel d i j j ⟪Y i,Y j⟫ ⟪Y i,Y j⟫ 1 := by simp [roots,ha.2]


end Thomson18.Crossing.Star

