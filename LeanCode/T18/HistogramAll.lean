import T18.HistogramPilot
import T18.HistogramContact0
import T18.HistogramContact1
import T18.HistogramContact2
import T18.HistogramContact3
import T18.HistogramContact4
import T18.HistogramContact6
import T18.HistogramContact7
import T18.HistogramContact8

/-! All nine three-contact histogram signs. The pilot remains a separate
module. The other eight checks use the ordered-octant reduction. -/
namespace Thomson18.Histogram.Contacts

theorem all (r : Index) : TripleCheck r true true true := by
  fin_cases r
  · exact C0.checked
  · exact C1.checked
  · exact C2.checked
  · exact C3.checked
  · exact C4.checked
  · exact Pilot.checked
  · exact C6.checked
  · exact C7.checked
  · exact C8.checked

structure Remaining : Prop where
  t0 : ∀ r, TripleCheck r false false false
  t1 : ∀ r, TripleCheck r false false true
  t2 : ∀ r, TripleCheck r false true true

theorem Remaining.triples (h : Remaining) : TripleChecks := ⟨h.t0,h.t1,h.t2,all⟩

theorem Remaining.pilot (h : Remaining) : Pilot.Remaining :=
  ⟨h.t0,h.t1,h.t2,fun r _ => all r⟩

#print axioms all
#print axioms Remaining.triples
end Thomson18.Histogram.Contacts
