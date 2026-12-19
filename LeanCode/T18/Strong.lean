import T18.StrongArchive
import T18.StrongNumeric

/-! C10. Exact graph identities and the arithmetic required by all leaves
of the strong-domain trees. -/
namespace Thomson18.Strong
noncomputable section

theorem all_queued : CAP.Enum.allList (fun k => Queue.queue.contains k) Queue.trees = true :=
  by decide +kernel

theorem record_of_key {s : Nat × Plan} (hs : s ∈ archive) :
    ∃ r ∈ Queue.records, r.graph = s.1 :=
  have key : s.1 ∈ Queue.trees := archive_keys ▸ List.mem_map_of_mem hs
  have q := (CAP.Enum.allList_iff _ _).mp all_queued s.1 key
  Queue.graph_record (List.contains_iff_mem.mp q)

/-- A numerical premise. Scan rejects an invalid branch even if its
geometric box would be empty. The graph and plan are never user parameters. -/
def LeafPrices : Prop :=
  ∀ r : Queue.Row, ∀ hr : r ∈ Queue.records, ∀ s ∈ archive,
    s.1 = r.graph → Compare (integerGrid hr) s.2 Tree.full

theorem checked_of (h : LeafPrices) : Checked archive :=
  fun s hs =>
    let ⟨r,hr,he⟩ := record_of_key hs
    (compare_sound (h r hr s hs he.symm) 0).1

theorem prices_of (h : LeafPrices) : PricedArchive archive :=
  fun r hr s hs he =>
    (grid_eq hr) ▸ (compare_sound (h r hr s hs he) 0).2

theorem treeExclusions_of (h : LeafPrices) : Queue.TreeExclusions :=
  reduce (checked_of h) archive_keys (prices_of h)

end
end Thomson18.Strong

