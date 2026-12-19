import T18.VectorFirst
import T18.VectorJobs.F4B08M2
import T18.VectorJobs.F4B08M0
import T18.VectorJobs.F4B08M1
import T18.VectorJobs.F4B16M2
import T18.VectorJobs.F4B16M0
import T18.VectorJobs.F4B16M1
import T18.VectorJobs.F5B05M2
import T18.VectorJobs.F5B05M0
import T18.VectorJobs.F5B05M1

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Subset
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
theorem unit0 : Done (tickets F4B08M2.block F4B08M2.xs) := done_all (b := F4B08M2.block) (xs := F4B08M2.xs) certP02 F4B08M2.accepted
theorem unit1 : Done (tickets F4B08M0.block F4B08M0.xs) := done_all (b := F4B08M0.block) (xs := F4B08M0.xs) certP00 F4B08M0.accepted
theorem unit2 : Done (tickets F4B08M1.block F4B08M1.xs) := done_all (b := F4B08M1.block) (xs := F4B08M1.xs) certP01 F4B08M1.accepted
theorem unit3 : Done (tickets F4B16M2.block F4B16M2.xs) := done_all (b := F4B16M2.block) (xs := F4B16M2.xs) certP02 F4B16M2.accepted
theorem unit4 : Done (tickets F4B16M0.block F4B16M0.xs) := done_all (b := F4B16M0.block) (xs := F4B16M0.xs) certP00 F4B16M0.accepted
theorem unit5 : Done (tickets F4B16M1.block F4B16M1.xs) := done_all (b := F4B16M1.block) (xs := F4B16M1.xs) certP01 F4B16M1.accepted
theorem unit6 : Done (tickets F5B05M2.block F5B05M2.xs) := done_all (b := F5B05M2.block) (xs := F5B05M2.xs) certP02 F5B05M2.accepted
theorem unit7 : Done (tickets F5B05M0.block F5B05M0.xs) := done_all (b := F5B05M0.block) (xs := F5B05M0.xs) certP00 F5B05M0.accepted
theorem unit8 : Done (tickets F5B05M1.block F5B05M1.xs) := done_all (b := F5B05M1.block) (xs := F5B05M1.xs) certP01 F5B05M1.accepted
def members := (((((tickets F4B08M2.block F4B08M2.xs) ++ (tickets F4B08M0.block F4B08M0.xs)) ++ ((tickets F4B08M1.block F4B08M1.xs) ++ (tickets F4B16M2.block F4B16M2.xs))) ++ (((tickets F4B16M0.block F4B16M0.xs) ++ (tickets F4B16M1.block F4B16M1.xs)) ++ ((tickets F5B05M2.block F5B05M2.xs) ++ (tickets F5B05M0.block F5B05M0.xs)))) ++ (tickets F5B05M1.block F5B05M1.xs))
theorem verified : Done members := (together (together (together (together unit0 unit1) (together unit2 unit3)) (together (together unit4 unit5) (together unit6 unit7))) unit8)
theorem count : members.length = 7298 := by
  simp only [members,tickets,List.length_append,List.length_map,F4B08M2.count, F4B08M0.count, F4B08M1.count, F4B16M2.count, F4B16M0.count, F4B16M1.count, F5B05M2.count, F5B05M0.count, F5B05M1.count]
  <;> rfl
#print axioms verified
#print axioms count
end Thomson18.Whole.Factor.Permute.Vector.Subset
