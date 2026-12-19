import T18.DeleteSeeds

/-!
Record 37372 has one actual continuation through a first deletion.
At the next node both budget-feasible moves above the lower bound
have grade 3107, strictly higher than the inherited 3104.
-/

noncomputable section
open Thomson18.Queue (Vertex)
namespace Thomson18.Deletion.Trail.Nested

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option profiler.threshold 25

def seed : Graph := 37593743259776991905305293229159966409440496272
def nextEdge : Candidate := ⟨(13,3),(12,16),37593743259776991905305274339694034930859641488⟩
def child : Proof := .node (.high 3) []
def skip (i j u v : Vertex) : Candidate × Proof := (⟨(i,j),(u,v),0⟩,.node .excess [])
def alternates : List (Candidate × Proof) :=
  [skip 3 1 4 5,
    skip 5 3 1 16,
    skip 8 3 6 10,
    skip 12 3 10 13,
    skip 16 3 5 13]
def root : Proof := .node (.high 3) ((nextEdge,child) :: alternates)

theorem entered : trial seed 5 (grade 11 11) 3 13 3 = true ∧
    budget seed 4 13 3 = true ∧ offer seed 13 3 = 3104 ∧
    two seed nextEdge = true ∧ cheaper seed nextEdge.alt 3104 = false ∧
    removes seed nextEdge = true ∧ chosen 4 nextEdge [] = true ∧
    Debt.bypass nextEdge.child 4 child = false := by decide +kernel

theorem inherited : scan [] 4 3104 nextEdge.child (nextEdge.extend []) child = true ∧
    scan [] 4 (grade 11 11) nextEdge.child (nextEdge.extend []) child = false :=
  by decide +kernel

theorem missing_reply :
    scan [] 5 (grade 11 11) seed [] (.node (.high 3) alternates) = false := by decide +kernel

set_option profiler true in
#count_heartbeats in
theorem complete : scan [] 5 (grade 11 11) seed [] root = true := by decide +kernel

theorem walks_one (xs : List Whole.Block) : Walks xs [seed] :=
  fun g hg =>
    have eq := List.mem_singleton.mp hg
    ⟨[],root,by simp,Bool.or_eq_true_iff.mpr (.inr (eq.symm ▸ complete))⟩

theorem together (xs : List Whole.Block) : Walks xs (Pilot.roots ++ [seed]) :=
  (Pilot.family xs).append (walks_one xs)

#print axioms entered
#print axioms inherited
#print axioms missing_reply
#print axioms together
end Thomson18.Deletion.Trail.Nested
