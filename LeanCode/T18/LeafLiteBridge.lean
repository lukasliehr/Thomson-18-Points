import T18.LeafLite
import T18.LeafFastGrid
import T18.LeafAlign

/-! One analytic bridge for every arithmetic-only batch. -/
namespace Thomson18.Leaf.Lite
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 14000

def job (z : Job) : Short.Run.Job := ⟨z.types,z.boxes,z.data⟩
def lift (r : Record) : Short.Record := ⟨r.key,r.adj,r.thin,r.n,r.t,job r.job⟩

theorem allPairs_eq : allPairs = Queue.allPairs := rfl
theorem every_eq : every = Ordered.every := rfl
theorem adjacency_eq (r : Record) :
    adjacency r = Short.Fast.adjacency (lift r) := rfl
theorem endpoint_eq (r : Record) :
    endpoints r = Short.Fast.endpoints (lift r) := rfl
theorem row_eq (r : Record) :
    row r = Short.Fast.row (lift r) :=
  funext fun p => by
    simp only [row,Short.Fast.row,endpoint_eq]
    rfl
theorem audit_eq : audit = Block.audit := rfl
theorem pb_eq (r : Record) :
    r.job.pb = (lift r).job.pb := rfl
theorem initial_eq : initial = Block.initial := rfl

theorem ready_eq (r : Record) :
    readyB r = Short.Fast.readyB (lift r) := by
  rw [readyB, allPairs_eq, every_eq, adjacency_eq, row_eq, audit_eq, pb_eq, initial_eq]
  rfl

theorem cat_eq : cat = Shared.cat := by
  rfl

theorem test_eq (z : Job) (i : Nat) :
    tested z i = Short.Run.tested (job z) i := by
  rfl

theorem verified {r : Record} (h : Accepted r) : Short.Accepted (lift r) :=
  ⟨Short.Fast.ready_ok ((ready_eq r).symm.trans h.1),
   fun j hj => (test_eq _ j).symm.trans (h.2 _ hj)⟩

theorem transport {rs : List Record} (h : Covered rs) : Short.Covered (rs.map lift) :=
  fun _ ht =>
    let ⟨r,hr,he⟩ := List.mem_map.mp ht
    he ▸ verified (h r hr)

end
end Thomson18.Leaf.Lite

