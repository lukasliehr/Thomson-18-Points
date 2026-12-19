import T18.AnchorsReflRecord

/-! # Stored Taylor-free parts of the record polynomials: soundness

The expensive part `coreP D vT` of the mirrored record polynomial does not depend on the
Taylor data of a band.  The kernel computes it once per record, one harmonic degree at a
time (`layersOk`), and compares the assembled result with a list of slices: the polynomial
is `∑ m, slice m * t ^ m` and no slice contains the third variable.  Horner's rule then
substitutes the affine coordinate of a band for `t`. -/
namespace Thomson18.Anchors.Refl
variable (r s t : ℝ)

theorem ev_flat {p : Pol} (h : flat p = true) (t' : ℝ) : ev p r s t = ev p r s t' := by
  induction p with
  | nil => rw [ev_nil, ev_nil]
  | cons a p ih =>
    simp only [flat, List.all_cons, Bool.and_eq_true] at h ih
    have hk : a.k = 0 := Nat.eq_of_beq_eq_true h.1
    rw [ev_cons, ev_cons, ih h.2]
    simp [Tm.ev, hk]

theorem ev_horner (τ : Pol) : ∀ qs : List Pol, flatAll qs = true →
    ev (horner τ qs) r s t = ev (horner vT qs) r s (ev τ r s t)
  | [], _ => by rw [horner, horner, ev_nil, ev_nil]
  | q :: qs, h => by
    have h' : flat q = true ∧ flatAll qs = true := by
      simpa only [flatAll, List.all_cons, Bool.and_eq_true] using h
    rw [horner, horner, ev_add, ev_add, ev_mul, ev_mul, ev_vT, ev_horner τ qs h'.2,
      ev_flat r s t h'.1 (ev τ r s t)]

theorem layers_sound {D : Data} {τ : Pol} : ∀ (ls : List Pol) (n : ℕ),
    layersOk D τ n ls = true →
    ev (sumRange (layerP D τ) (n + ls.length)) r s t =
      ev (sumRange (layerP D τ) n) r s t + ev (sumList ls) r s t
  | [], n, _ => by simp [sumList, ev_nil]
  | l :: ls, n, h => by
    have h' : isZero (sub (layerP D τ n) l) = true ∧ layersOk D τ (n+1) ls = true := by
      simpa only [layersOk, Bool.and_eq_true] using h
    have e : n + (l :: ls).length = (n+1) + ls.length := by
      rw [List.length_cons]; omega
    have hz := ev_isZero r s t h'.1
    rw [ev_sub] at hz
    rw [e, layers_sound ls (n+1) h'.2, sumRange, ev_add, sumList, ev_add]
    linarith

theorem coreWith_congr {D : Data} (τ : Pol) {lin lin' : Pol}
    (h : ev lin r s t = ev lin' r s t) :
    ev (coreWith D τ lin) r s t = ev (coreWith D τ lin') r s t := by
  simp only [coreWith, ev_add, ev_mul, ev_smul, h]

/-- The Taylor-free part from its stored layers and slices. -/
theorem core_of_layers {D : Data} (lits slices : List Pol) (hlen : lits.length = D.d)
    (hl : layersOk D vT 0 lits = true)
    (hasm : isZero (sub (coreWith D vT (sumList lits)) (horner vT slices)) = true) :
    ev (coreP D vT) r s t = ev (horner vT slices) r s t := by
  have h1 := layers_sound r s t lits 0 hl
  rw [Nat.zero_add, hlen, sumRange, ev_nil, zero_add] at h1
  have h2 := ev_isZero r s t hasm
  rw [ev_sub] at h2
  rw [coreP, coreWith_congr r s t vT h1]
  linarith

/-- The record polynomial from a stored copy of its Taylor-free part. -/
theorem raw_of_core {D : Data} {R : Record} (hf : Fits D R) (C : List Pol)
    (hC : flatAll C = true)
    (hcore : ∀ r s t : ℝ, ev (coreP D vT) r s t = ev (horner vT C) r s t)
    (d a : ℚ) (τ : Pol) :
    ev (add (headP D.c d a τ) (horner τ C)) r s t = R.raw d a r s (ev τ r s t) := by
  have h1 := rawP_sound r s (ev τ r s t) hf d a vT
  rw [rawP, ev_add, hcore, ev_vT, headP_sound, ev_vT] at h1
  rw [ev_add, ev_horner r s t τ C hC, headP_sound, ← h1]

theorem rowP_sound {D E : Data} {R S : Record} (hD : Fits D R) (hE : Fits E S)
    (CD CE : List Pol) (fD : flatAll CD = true) (fE : flatAll CE = true)
    (kD : ∀ r s t : ℝ, ev (coreP D vT) r s t = ev (horner vT CD) r s t)
    (kE : ∀ r s t : ℝ, ev (coreP E vT) r s t = ev (horner vT CE) r s t)
    (lo hi z eps : ℚ) (τ : Pol) :
    ev (rowP D.c E.c CD CE lo hi z eps τ) r s t =
      blend R S lo hi z r s (ev τ r s t) - eps := by
  rw [rowP, ev_sub, ev_con, ev_add, ev_mul, ev_mul, raw_of_core r s t hD CD fD kD,
    raw_of_core r s t hE CE fE kE, ev_sub, ev_sub, ev_con, ev_con, blend]

/-- Minus the product of the two Cauchy margins of a triple. -/
noncomputable def guard (r s t : ℝ) : ℝ :=
  -((2 + 2*t - ((1 - r^2/2) + (1 - s^2/2))^2) * (2 - 2*t - ((1 - r^2/2) - (1 - s^2/2))^2))

theorem guardP_sound (τ : Pol) : ev (guardP τ) r s t = guard r s (ev τ r s t) := by
  simp only [guardP, guard, ev_smul, ev_mul, ev_sub, ev_add, ev_con, ev_pow, uP_sound,
    vP_sound]
  push_cast
  ring

end Thomson18.Anchors.Refl
