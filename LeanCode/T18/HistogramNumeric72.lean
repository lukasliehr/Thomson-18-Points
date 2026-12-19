import T18.HistogramNumeric
import T18.HistogramStage72

noncomputable section
namespace Thomson18.Histogram.Order.Numerical
set_option Elab.async false

structure Stage72Data : Prop where
  row62 : Double 6
  row82 : Double 8
  row80 : Free 8

theorem Stage72Data.triples (h : Stage72Data) : TripleChecks :=
  Stage72.Remaining.triples ⟨h.row62.checked,h.row82.checked,h.row80.checked⟩

#print axioms Stage72Data.triples
end Thomson18.Histogram.Order.Numerical
