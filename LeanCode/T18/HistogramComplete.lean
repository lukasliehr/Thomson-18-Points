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
import T18.HistogramRouteFreeC4
import T18.HistogramRouteDoubleC7
import T18.HistogramRouteDoubleC6
import T18.HistogramRouteDoubleC8
import T18.HistogramRouteFreeC8

/-! Checked ordered histogram rows. Open signs: 0. -/
namespace Thomson18.Histogram.Complete

theorem triples : TripleChecks := by
  refine ⟨?_,?_,?_,Contacts.all⟩
  · intro r
    fin_cases r
    · exact Order.Pilot.checked
    · exact Mixed.FC1.checked
    · exact Mixed.FC2.checked
    · exact Mixed.FC3.checked
    · exact Order.RouteFreeC4.checked
    · exact Order.RouteFreeC5.checked
    · exact Order.RouteFreeC6.checked
    · exact Order.RouteFreeC7.checked
    · exact Order.RouteFreeC8.checked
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
    · exact Order.RouteDoubleC6.checked
    · exact Order.RouteDoubleC7.checked
    · exact Order.RouteDoubleC8.checked

theorem checks : Checks := triples.checks

open Finset CAP.Wsos CAP.ThreePoint Labelled DrawingCounts DrawingCounts.Triple Crossing

theorem local_terms {Y : Configuration} (hy : Admissible Y)
    (hs : Gap.Stationary Y) (hc : Crossing.Price.Cap Y) (hd : Degrees Y) :
    Prices.LocalTerms Y := Histogram.local_terms checks hy hs hc hd

theorem trial {Y : Configuration} (hy : Admissible Y)
    (hs : Gap.Stationary Y) (hc : Crossing.Price.Cap Y) (hd : Degrees Y) :
    Cover.Trial Y := Histogram.trial checks hy hs hc hd

#print axioms checks
#print axioms local_terms
#print axioms trial
end Thomson18.Histogram.Complete
