import T18.QueueData

/-! Queue integrity and the complete partition of the seventy graph records. -/
namespace Thomson18.Queue
open CAP.Enum
noncomputable section

def routed (r : Row) : Bool :=
  match r.route with
  | .tree => trees.contains r.graph
  | .direct => direct.contains r.graph
  | .cut => cuts.contains r.graph
  | .common => localized.contains r.graph

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
theorem partition :
    records.map Row.graph = queue ∧ queue.length = 70 ∧ queue.Nodup ∧
    (trees ++ direct ++ cuts ++ localized).Nodup ∧
    trees.length = 50 ∧ direct.length = 3 ∧ cuts.length = 2 ∧ localized.length = 15 ∧
    candidate ∈ localized ∧ allList routed records = true := by decide +kernel

theorem checked : allList check records = true := by decide +kernel

end
end Thomson18.Queue
