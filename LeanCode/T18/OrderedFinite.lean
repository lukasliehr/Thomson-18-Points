import T18.OrderedLeaves
import T18.OrderedArithmetic

/-! The only outstanding C11 checks in this theorem are the numerical
leaf witnesses. All geometry and order implications for the ordered
records have been reduced to integers. -/
namespace Thomson18.Ordered
noncomputable section
open Replay

def IntegerWitnesses : Prop := (∀ j ∈ jobsA, Numbers j) ∧ (∀ j ∈ jobsB, Numbers j)

theorem exceptions_of_integers (h : IntegerWitnesses) : Exceptions :=
  exceptions_of_leafPrices ⟨fun _ hj => numbers_priced (h.1 _ hj),
    fun _ hj => numbers_priced (h.2 _ hj)⟩

#print axioms exceptions_of_integers

end
end Thomson18.Ordered

