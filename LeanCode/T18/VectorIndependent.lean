import T18.VectorFirst
import T18.VectorJobs.F3B06M2
import T18.VectorJobs.F3B06M0
import T18.VectorJobs.F3B06M1
import T18.VectorJobs.F4B37M2
import T18.VectorJobs.F4B37M0
import T18.VectorJobs.F4B37M1
import T18.VectorJobs.F5B22M2
import T18.VectorJobs.F5B22M0
import T18.VectorJobs.F5B22M1

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Independent
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
theorem unit0 : Done (tickets F3B06M2.block F3B06M2.xs) := done_all (b := F3B06M2.block) (xs := F3B06M2.xs) certP02 F3B06M2.accepted
theorem unit1 : Done (tickets F3B06M0.block F3B06M0.xs) := done_all (b := F3B06M0.block) (xs := F3B06M0.xs) certP00 F3B06M0.accepted
theorem unit2 : Done (tickets F3B06M1.block F3B06M1.xs) := done_all (b := F3B06M1.block) (xs := F3B06M1.xs) certP01 F3B06M1.accepted
theorem unit3 : Done (tickets F4B37M2.block F4B37M2.xs) := done_all (b := F4B37M2.block) (xs := F4B37M2.xs) certP02 F4B37M2.accepted
theorem unit4 : Done (tickets F4B37M0.block F4B37M0.xs) := done_all (b := F4B37M0.block) (xs := F4B37M0.xs) certP00 F4B37M0.accepted
theorem unit5 : Done (tickets F4B37M1.block F4B37M1.xs) := done_all (b := F4B37M1.block) (xs := F4B37M1.xs) certP01 F4B37M1.accepted
theorem unit6 : Done (tickets F5B22M2.block F5B22M2.xs) := done_all (b := F5B22M2.block) (xs := F5B22M2.xs) certP02 F5B22M2.accepted
theorem unit7 : Done (tickets F5B22M0.block F5B22M0.xs) := done_all (b := F5B22M0.block) (xs := F5B22M0.xs) certP00 F5B22M0.accepted
theorem unit8 : Done (tickets F5B22M1.block F5B22M1.xs) := done_all (b := F5B22M1.block) (xs := F5B22M1.xs) certP01 F5B22M1.accepted
def members := (((((tickets F3B06M2.block F3B06M2.xs) ++ (tickets F3B06M0.block F3B06M0.xs)) ++ ((tickets F3B06M1.block F3B06M1.xs) ++ (tickets F4B37M2.block F4B37M2.xs))) ++ (((tickets F4B37M0.block F4B37M0.xs) ++ (tickets F4B37M1.block F4B37M1.xs)) ++ ((tickets F5B22M2.block F5B22M2.xs) ++ (tickets F5B22M0.block F5B22M0.xs)))) ++ (tickets F5B22M1.block F5B22M1.xs))
theorem verified : Done members := (together (together (together (together unit0 unit1) (together unit2 unit3)) (together (together unit4 unit5) (together unit6 unit7))) unit8)
theorem count : members.length = 10272 := by
  simp only [members,tickets,List.length_append,List.length_map,F3B06M2.count, F3B06M0.count, F3B06M1.count, F4B37M2.count, F4B37M0.count, F4B37M1.count, F5B22M2.count, F5B22M0.count, F5B22M1.count]
  <;> rfl
#print axioms verified
#print axioms count
end Thomson18.Whole.Factor.Permute.Vector.Independent
