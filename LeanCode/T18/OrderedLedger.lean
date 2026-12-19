import T18.OrderedArchive

/-! The order of all source rows and the exact number of 900-byte
payloads required by the ordered forest for each graph. -/
namespace Thomson18.Ordered.Replay
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

def requests (ss : List Stage) : List (Stage × Cut) :=
  ss.flatMap fun a => a.rows.map fun c => (a,c)
def source (j : Job) := (j.a, j.c)

theorem matchedA : jobsA.map source = requests stagesA := by rfl
theorem matchedB : jobsB.map source = requests stagesB := by rfl

def sizeOfForest : List Job → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun j _ r => Nat.add j.tree.leaves r)
theorem countA : sizeOfForest jobsA = 33937 := by decide +kernel
theorem countB : sizeOfForest jobsB = 381299 := by decide +kernel

theorem request_mem {ss : List Stage} {a : Stage} {c : Cut}
    (ha : a ∈ ss) (hc : c ∈ a.rows) : (a,c) ∈ requests ss :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨c,hc,rfl⟩⟩

end
end Thomson18.Ordered.Replay

