import T18.FamilyGroupKernel
import T18.FamilyArithmeticKron

/-! The shared-column predicate now reads the 21 Gram rows only once. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyGroup.KronBatch
open Queue

structure Verified (r : Record) : Prop where
  arithmetic : FamilyArithmetic.Kron.passed (masks r.requests) r.witness r.prices = true
  columns_ok : allPairs (indexed r.requests r.columns) = true
  eligible : scanned r.block r.columns r.indices

def Valid (xs : List Record) := ∀ r ∈ xs, Verified r
theorem cons {r : Record} {rs : List Record} (h : Verified r) (rest : Valid rs) : Valid (r::rs) :=
  fun c hc => (List.mem_cons.mp hc).elim (fun e => e.symm ▸ h) (rest c)

theorem append {r s : List Record} (a : Valid r) (b : Valid s) : Valid (r ++ s) :=
  fun x hx => (List.mem_append.mp hx).elim (a x) (b x)

end Thomson18.Whole.Factor.FamilyGroup.KronBatch
