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
import T18.HistogramRouteDoubleC2
import T18.HistogramRouteFreeC7
import T18.HistogramRouteFreeC5
import T18.HistogramRouteDoubleC1
import T18.HistogramRouteDoubleC4
import T18.HistogramRouteDoubleC5

/-! Checked ordered histogram rows. Open signs: 5. -/
namespace Thomson18.Histogram.Stage52

structure Remaining : Prop where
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
    · exact Order.RouteFreeC5.checked
    · exact Order.RouteFreeC6.checked
    · exact Order.RouteFreeC7.checked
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
    · exact Order.RouteDoubleC1.checked
    · exact Order.RouteDoubleC2.checked
    · exact Mixed.DoubleC3.checked
    · exact Order.RouteDoubleC4.checked
    · exact Order.RouteDoubleC5.checked
    · exact h.row62
    · exact h.row72
    · exact h.row82

#print axioms Remaining.triples
end Thomson18.Histogram.Stage52
