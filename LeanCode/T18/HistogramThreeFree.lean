import T18.HistogramNoncontact
import T18.HistogramMixedFree1
import T18.HistogramMixedFree3

/-! The three smallest no-contact cases share one checked determinant grid. -/
namespace Thomson18.Histogram.FreeSet

structure Remaining : Prop where
  t0 : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 3 → TripleCheck r false false false
  t1 : ∀ r, TripleCheck r false false true
  t2 : ∀ r, TripleCheck r false true true

theorem Remaining.pilot (h : Remaining) : Mixed.Remaining :=
  ⟨fun r h₂ =>
    (eq_or_ne r 1).elim (fun e => e.symm ▸ Mixed.FC1.checked) fun h₁ =>
      (eq_or_ne r 3).elim (fun e => e.symm ▸ Mixed.FC3.checked) (h.t0 r h₁ h₂),h.t1,h.t2⟩

theorem Remaining.triples (h : Remaining) : TripleChecks := h.pilot.triples

#print axioms Remaining.triples
end Thomson18.Histogram.FreeSet
