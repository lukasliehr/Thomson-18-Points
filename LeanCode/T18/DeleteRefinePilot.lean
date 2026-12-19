import T18.DeleteRefined

/-!
Two genuine order-18 seeds. The first requires a strict secondary
comparison. The second uses a nonidentity automorphism and then
continues through the surviving deletion.
-/

noncomputable section
open Thomson18.Queue (Code Vertex)
namespace Thomson18.Deletion.Refine.Pilot

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def skip (i j u v : Vertex) : Candidate × Proof := (⟨(i,j),(u,v),0⟩,.node .excess [])
def next (i j u v : Vertex) (g : Graph) (t : Proof) : Candidate × Proof := (⟨(i,j),(u,v),g⟩,t)

-- Record 97559
def tieKey : Graph := 28935310156393484843427775637057746963459778592
def tieProof : Proof := (.node (.high 14) [skip 14 0 2 12, skip 14 8 10 17, skip 15 11 9 16, next 16 15 4 11 28935310156393484843427775637057746963458730016 (.node .excess [])])
def move : Candidate := ⟨(16,15),(4,11),28935310156393484843427775637057746963458730016⟩

theorem comparison : chosen 4 move [] = true ∧
    cost move.child move.del = 801077783718528082 ∧
    cost move.child move.alt = 801077783718528082 ∧
    detail move.child move.del = 3458818272433004405 ∧
    detail move.child move.alt = 1238788891515668601 ∧
    holds move.child move.del move.alt = false := by decide +kernel

theorem tie_ok : scan [] [] 5 (Trail.grade 11 11) tieKey [] tieProof = true :=
  by decide +kernel

theorem old_fails : Trail.scan [] 5 (Trail.grade 11 11) tieKey [] tieProof = false :=
  by decide +kernel

-- Record 8723
def orbitKey : Graph := 40353291698124239373980000027152787757244742656
def orbitProof : Proof := (.node (.high 3) [next 2 0 15 16 17517328614828881277047424515960865575120796672 (.node (.high 3) []), skip 3 0 12 13, skip 14 0 12 16, skip 17 3 8 9])
def swap : Code := ⟨660620569512781473301774368,660620569512781473301774368⟩

theorem witness : earlier orbitKey [] 16 0 swap = true ∧
    earlier orbitKey [] 15 0 swap = true ∧ earlier orbitKey [] 2 0 swap = false :=
  by decide +kernel

theorem orbit_ok : scan [] [swap] 5 (Trail.grade 11 11) orbitKey [] orbitProof = true :=
  by decide +kernel

theorem no_symmetry_fails : scan [] [] 5 (Trail.grade 11 11) orbitKey [] orbitProof = false :=
  by decide +kernel

theorem lost_inverse_fails :
    scan [] [{ swap with rev := 0 }] 5 (Trail.grade 11 11) orbitKey [] orbitProof = false :=
  by decide +kernel

def sample : List Graph := [tieKey,orbitKey]

theorem distinct : (Trail.Paired.roots ++ sample).length = 36 ∧
    (Trail.Paired.roots ++ sample).Nodup := by decide +kernel

theorem coverage (xs : List Whole.Block) : Walks xs sample :=
  fun g hg =>
    have splitKey : g = tieKey ∨ g = orbitKey := by simpa [sample] using hg
    splitKey.elim
      (fun e => .inr ⟨[],[],tieProof,by simp,e.symm ▸ tie_ok⟩)
      (fun e => .inr ⟨[],[swap],orbitProof,by simp,e.symm ▸ orbit_ok⟩)

def remaining (roots : List Graph) :=
  (Trail.Pilot.remaining roots).filter fun g => !(sample.contains g)

theorem traversal_of_remaining {xs : List Whole.Block} {roots : List Graph}
    (generation : Generation.Priority.Reached 18 roots)
    (other : Walks xs (remaining roots)) : Cover.Traversal xs :=
  traversal generation fun g hg =>
    if pilot : g ∈ sample then coverage xs g pilot
    else other g (List.mem_filter.mpr ⟨hg,by simp [pilot]⟩)

#print axioms comparison
#print axioms old_fails
#print axioms no_symmetry_fails
#print axioms lost_inverse_fails
#print axioms distinct
#print axioms coverage
#print axioms traversal_of_remaining
end Thomson18.Deletion.Refine.Pilot
