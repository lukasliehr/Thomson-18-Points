import T18.HistogramThreeFree
import T18.HistogramSingleC0
import T18.HistogramDoubleC3

/-! Noncontact pilots combined with the verified three-contact family. -/
namespace Thomson18.Histogram.Samples

structure Remaining : Prop where
  t0 : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 3 → TripleCheck r false false false
  t1 : ∀ r, r ≠ 0 → TripleCheck r false false true
  t2 : ∀ r, r ≠ 3 → TripleCheck r false true true

theorem Remaining.free (h : Remaining) : FreeSet.Remaining :=
  ⟨h.t0, fun r => (eq_or_ne r 0).elim
       (fun e => e.symm ▸ Mixed.SingleC0.checked) (h.t1 r),
    fun r => (eq_or_ne r 3).elim
       (fun e => e.symm ▸ Mixed.DoubleC3.checked) (h.t2 r)⟩

theorem Remaining.triples (h : Remaining) : TripleChecks := h.free.triples

#print axioms Remaining.triples
end Thomson18.Histogram.Samples
