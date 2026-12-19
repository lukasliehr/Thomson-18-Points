import T18.PriorPackets
import T18.PriorCatalogProof

/-! Transfer a mixed series with previously excluded slots to the
original `Ready` interface with a single analytic import. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Prior.Packets
open Queue OrdinaryBatch
set_option Elab.async false

theorem one (hc : ∀ X, Competitive X → Cover.Constraints X)
    {u : Packet} (h : Certified u) : Ready [u.parameters.b] := by
  cases h with
  | standard hp hm =>
      exact Catalog.finish hc (u := u) (OrdinaryBatch.done hc hp) hm
  | fused hp hm =>
      exact Catalog.finish hc (u := u) (OrdinaryBatch.Fused.done hc hp) hm

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X)
    {us : List Packet} (h : Accepted us) : Ready (blocks us) := by
  intro b hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
  exact one hc (h u hu) _ (List.mem_singleton.mpr rfl)

#print axioms one
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.Prior.Packets
