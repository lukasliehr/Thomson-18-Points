import T18.GraphBoundsCode

/-! Convert each checked polynomial back into its comparison on coplanar
and noncoplanar triples. The circuit and the Bernstein witness must agree
coefficient by coefficient after clearing the denominators. -/
noncomputable section
namespace Thomson18.Crossing.Price.Code
open Finset CAP.Wsos
set_option maxHeartbeats 800000
set_option maxRecDepth 12000


theorem certified {i j k : Label} {P : CAP.Bernstein.Params} {A D d : ℕ}
    (hd : 0 < d) (h : (program i j k).agreesR P A d = true)
    (hc : Bern.ConeOK P D d (span (kind i j)) (span (kind i k)) (span (kind j k)))
    (hs : Bern.Sign P A D) : Good i j k :=
  fun x hx y hy z hz he =>
    let ⟨hc',wx,wy,wz,ha⟩ := hc
    let ⟨hx',ex⟩ := Bern.Span.param wx (to_span hx)
    let ⟨hy',ey⟩ := Bern.Span.param wy (to_span hy)
    let ⟨hz',ez⟩ := Bern.Span.param wz (to_span hz)
    have hdet := Bern.negDet_le hc' ha
      (x := (span (kind i j)).coord x) (y := (span (kind i k)).coord y)
      (z := (span (kind j k)).coord z) (by rw [ex,ey,ez]; exact he)
    have h₀ := div_nonneg (hs _ _ _ hx' hy' hz' hdet) (Nat.cast_nonneg (α := ℝ) d)
    have h₁ := h₀.trans_eq (R.agreesR_sound hd h _ _ _).symm
    sub_nonneg.mp (by simpa only [program_val,ex,ey,ez] using h₁)

end Thomson18.Crossing.Price.Code

