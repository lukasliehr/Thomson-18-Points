import T18.StrongJoined45

noncomputable section
namespace Thomson18.StrongPrice.Joined45
set_option maxHeartbeats 10000000
set_option maxRecDepth 48000
set_option Elab.async false

theorem covers : Queue.trees ⊆ keys ++ Leaf.Run.keys := by decide +kernel

theorem all_checked : Queue.TreeExclusions := by
  apply discharge
  constructor
  intro r hr s hs he missing
  have hk : s.1 ∈ Compact.plans.map Prod.fst := List.mem_map_of_mem hs
  rw [Compact.keys, he] at hk
  exact (missing (covers hk)).elim

#print axioms covers
#print axioms all_checked
end Thomson18.StrongPrice.Joined45
