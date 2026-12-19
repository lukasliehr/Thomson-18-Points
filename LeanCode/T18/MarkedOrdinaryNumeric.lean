import T18.MarkedPartial
import T18.MarkedR09

/-! A residual ordinary endpoint only needs integer comparisons and finite
checks on packed polynomial data. The conversion from those checks to the
real inequality is proved here, including the ordered chart condition. -/
noncomputable section
namespace Thomson18.Marked.Box12.Numeric
open CAP.Bernstein
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

def Certificate (r : Fin 19) : Prop :=
  ∃ (d raw wide : ℕ) (m : Model) (p : Fin 9 → Patch) (g : Fin 9 → Patch.Tests)
    (w : Fin 9 → Rapid.Wire) (l : Family.Plans),
    0 < d ∧ dataOk Small.shape raw = true ∧
    (Code.mixed (endpoint r)).agreesR Small.shape raw d = true ∧
    wide = Small.widened raw ∧ Cover.grid p ∧
    (∀ i, Cache.patchOK (p i)) ∧ m.test (endpoint r) = true ∧
    (∀ i, Patch.signs m (p i) (g i) = true) ∧
    (∀ i, Rapid.matched (endpoint r) (p i) (w i) = true) ∧
    Family.triples.all (Horner.test wide d m p w l) = true

theorem endpoint_checked {r : Fin 19} (h : Certificate r) : Cover.EndpointTest r := by
  obtain ⟨d,raw,x,m,p,g,w,l,hd,shape,bound,recode,grid,valid,model,signs,wires,roots⟩ := h
  have identity := Family.exact_mixed r (X := x) (m := raw) hd shape bound recode
  exact Horner.finish (r := r) (X := x) (d := d) (m := m) (p := p) (g := g)
    (w := w) (l := l) hd identity grid valid model signs wires roots

theorem sample : Certificate 9 :=
  ⟨R09.scalar,R09.words.1,R09.words.2,R09.model,R09.ps,R09.gs,R09.ws,R09.plans,
    R09.positive,R09.in_range,R09.mixed,R09.wide,R09.grid_ok,R09.patches,
    R09.model_ok,R09.signs,R09.wires,R09.all_ok⟩

def Remaining (done : List (Fin 19)) : Prop := ∀ r, r ∉ done → Certificate r

theorem restore {done : List (Fin 19)} (ok : Cell.Signed done)
    (h : Remaining done) : Cell.OrdinaryRemaining :=
  Cell.restore ok fun r hr _ _ _ hx hy hz hxy hyz hu hd _ =>
    Cell.ordinary_of_product (endpoint_checked (h r hr)) hx hy hz hxy hyz hu hd

theorem finish {done : List (Fin 19)} (ok : Cell.Signed done)
    (full : ∀ i, i ∈ done) : Cell.OrdinaryRemaining :=
  restore ok fun i hi => False.elim (hi (full i))

#print axioms sample
#print axioms endpoint_checked
#print axioms restore
#print axioms finish
end Thomson18.Marked.Box12.Numeric

