import T18.HistogramPlain

/-! Shared all-contact arithmetic. The input grid and the rounding width
do not depend on the source trial. Keep the entire coefficient computation
in a single kernel test to share the expression. -/
noncomputable section
namespace Thomson18.Histogram.Contacts
open CAP.Bernstein Crossing Crossing.Bern Crossing.Separation.Poly

def box : Params := Plain.grid 24 416 313 (2^328)
def cfg (d : ℕ) : Compression := ⟨128,2^52,d,14⟩
def small : Params := slim box (cfg 1)

theorem pre : Pre small := by unfold Pre; decide +kernel

abbrev algebra (r : Index) (d X : ℕ) : Bool :=
  (Code.program r true true true).agreesR box X d

end Thomson18.Histogram.Contacts
