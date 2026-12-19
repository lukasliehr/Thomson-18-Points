import T18.WholeRoutes
import T18.TreeCover
import T18.LabelledFive
import T18.Ordered
import T18.GraphBoundsHigh

/-! Relate the verified dispatch and tree archives to real energy.
The remaining arguments concern the marked and mixed tests, initial
map cover, price and factor inequalities, and the five labelled forms. -/

noncomputable section
namespace Thomson18
open Queue

structure SearchChecks (xs : List Whole.Block) : Prop where
  marked : ∀ X, Competitive X → Marked X
  mixed : ∀ X, Competitive X → Crossing.MixedTest X
  maps : Whole.MapCover xs
  whole : Whole.Routes xs
  ordinary : Tree.LeafPrices
  large : TreeExclusions
  ordered : Ordered.Exceptions
  five : Labelled.Five

theorem SearchChecks.domains {xs : List Whole.Block} (h : SearchChecks xs) :
    DomainConditions :=
  fun X hx => (h.marked X hx).geometric hx.1 (h.mixed X hx) hx.2.2

theorem SearchChecks.roots {xs : List Whole.Block} {n c : Nat}
    (h : SearchChecks xs) (hs : Whole.Summary xs n c) : Tree.RootCover :=
  fun X hx =>
    let ⟨σ, b, hb, i, hi, he⟩ := h.maps X hx
    let hy := competitive_perm hx σ
    ⟨σ, Whole.key b i, Whole.goes_to_root hs h.whole hb hi hy he, he⟩

theorem SearchChecks.localization {xs : List Whole.Block} {n c : Nat}
    (h : SearchChecks xs) (hs : Whole.Summary xs n c) : Localization :=
  localization_of_queue h.domains (Tree.queueCover_of h.domains (h.roots hs) h.ordinary)
    h.large (Ordered.transport h.ordered) (Labelled.final_bounds h.five)

#print axioms SearchChecks.localization
end Thomson18
