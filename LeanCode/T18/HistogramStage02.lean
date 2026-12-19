import T18.HistogramOrdered
import T18.HistogramRouteSingleC1
import T18.HistogramRouteSingleC5
import T18.HistogramRouteSingleC2
import T18.HistogramRouteSingleC8
import T18.HistogramRouteSingleC7
import T18.HistogramRouteSingleC3
import T18.HistogramRouteSingleC4
import T18.HistogramRouteSingleC6
import T18.HistogramRouteFreeC6
import T18.HistogramRouteDoubleC0

/-! Checked ordered histogram rows. Open signs: 11. -/
namespace Thomson18.Histogram.Stage02

structure Remaining : Prop where
  row22 : TripleCheck 2 false true true
  row70 : TripleCheck 7 false false false
  row50 : TripleCheck 5 false false false
  row12 : TripleCheck 1 false true true
  row42 : TripleCheck 4 false true true
  row52 : TripleCheck 5 false true true
  row40 : TripleCheck 4 false false false
  row72 : TripleCheck 7 false true true
  row62 : TripleCheck 6 false true true
  row82 : TripleCheck 8 false true true
  row80 : TripleCheck 8 false false false

theorem Remaining.triples (h : Remaining) : TripleChecks := by
  refine ⟨?_,?_,?_,Contacts.all⟩
  · intro r
    fin_cases r
    · exact Order.Pilot.checked
    · exact Mixed.FC1.checked
    · exact Mixed.FC2.checked
    · exact Mixed.FC3.checked
    · exact h.row40
    · exact h.row50
    · exact Order.RouteFreeC6.checked
    · exact h.row70
    · exact h.row80
  · intro r
    fin_cases r
    · exact Mixed.SingleC0.checked
    · exact Order.RouteSingleC1.checked
    · exact Order.RouteSingleC2.checked
    · exact Order.RouteSingleC3.checked
    · exact Order.RouteSingleC4.checked
    · exact Order.RouteSingleC5.checked
    · exact Order.RouteSingleC6.checked
    · exact Order.RouteSingleC7.checked
    · exact Order.RouteSingleC8.checked
  · intro r
    fin_cases r
    · exact Order.RouteDoubleC0.checked
    · exact h.row12
    · exact h.row22
    · exact Mixed.DoubleC3.checked
    · exact h.row42
    · exact h.row52
    · exact h.row62
    · exact h.row72
    · exact h.row82

#print axioms Remaining.triples
end Thomson18.Histogram.Stage02
