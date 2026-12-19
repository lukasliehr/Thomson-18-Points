import T18.HistogramMixedPilot

/-! The first all-noncontact witness removes index 2 from the outstanding
zero-contact subfamily. The earlier all-contact interface remains intact. -/
namespace Thomson18.Histogram.Mixed

structure Remaining : Prop where
  t0 : ∀ r, r ≠ 2 → TripleCheck r false false false
  t1 : ∀ r, TripleCheck r false false true
  t2 : ∀ r, TripleCheck r false true true

theorem Remaining.contacts (h : Remaining) : Contacts.Remaining :=
  ⟨fun r => (eq_or_ne r 2).elim (fun he => he.symm ▸ FC2.checked) (h.t0 r), h.t1,h.t2⟩

theorem Remaining.triples (h : Remaining) : TripleChecks := h.contacts.triples

#print axioms Remaining.triples
end Thomson18.Histogram.Mixed
