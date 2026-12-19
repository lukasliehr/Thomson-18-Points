import T18.HistogramOrderPilot
import T18.HistogramSamples

/-! First end-to-end propagation of strict product order through the
interior of the cut tree. Earlier successful modules are reused. -/
namespace Thomson18.Histogram.Order

structure Remaining : Prop where
  t0 : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → TripleCheck r false false false
  t1 : ∀ r, r ≠ 0 → TripleCheck r false false true
  t2 : ∀ r, r ≠ 3 → TripleCheck r false true true

theorem Remaining.samples (h : Remaining) : Samples.Remaining :=
  ⟨fun r h₁ h₂ h₃ => (eq_or_ne r 0).elim
    (fun e => e.symm ▸ Pilot.checked) (fun h₀ => h.t0 r h₀ h₁ h₂ h₃),
    h.t1,h.t2⟩

theorem Remaining.triples (h : Remaining) : TripleChecks := h.samples.triples

#print axioms Remaining.triples
end Thomson18.Histogram.Order
