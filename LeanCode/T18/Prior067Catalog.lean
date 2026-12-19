import T18.PriorCatalog
import T18.Prior067List

/-! The generic catalog returns the same 332 original slots as the
seven pre-existing family certificates for this particular block. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Prior.B067K2
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

theorem selected : Catalog.slots b = old := by decide +kernel
#print axioms selected
end Thomson18.Whole.Factor.Permute.Vector.Prior.B067K2
