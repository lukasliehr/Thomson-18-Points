import T18.VectorFirst
import T18.VectorJobs.F2B00M2
import T18.VectorJobs.F3B00M2
import T18.VectorJobs.F3B00M0
import T18.VectorJobs.F3B00M1
import T18.VectorJobs.F4B00M2
import T18.VectorJobs.F4B00M0
import T18.VectorJobs.F4B00M1
import T18.VectorJobs.F4B07M2
import T18.VectorJobs.F4B07M0
import T18.VectorJobs.F4B07M1
import T18.VectorJobs.F4B36M2
import T18.VectorJobs.F4B36M0
import T18.VectorJobs.F4B36M1
import T18.VectorJobs.F5B00M2
import T18.VectorJobs.F5B00M0
import T18.VectorJobs.F5B00M1

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Eleven
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
theorem unit0 : Done (tickets F2B00M2.block F2B00M2.xs) := done_all (b := F2B00M2.block) (xs := F2B00M2.xs) certP02 F2B00M2.accepted
theorem unit1 : Done (tickets F3B00M2.block F3B00M2.xs) := done_all (b := F3B00M2.block) (xs := F3B00M2.xs) certP02 F3B00M2.accepted
theorem unit2 : Done (tickets F3B00M0.block F3B00M0.xs) := done_all (b := F3B00M0.block) (xs := F3B00M0.xs) certP00 F3B00M0.accepted
theorem unit3 : Done (tickets F3B00M1.block F3B00M1.xs) := done_all (b := F3B00M1.block) (xs := F3B00M1.xs) certP01 F3B00M1.accepted
theorem unit4 : Done (tickets F4B00M2.block F4B00M2.xs) := done_all (b := F4B00M2.block) (xs := F4B00M2.xs) certP02 F4B00M2.accepted
theorem unit5 : Done (tickets F4B00M0.block F4B00M0.xs) := done_all (b := F4B00M0.block) (xs := F4B00M0.xs) certP00 F4B00M0.accepted
theorem unit6 : Done (tickets F4B00M1.block F4B00M1.xs) := done_all (b := F4B00M1.block) (xs := F4B00M1.xs) certP01 F4B00M1.accepted
theorem unit7 : Done (tickets F4B07M2.block F4B07M2.xs) := done_all (b := F4B07M2.block) (xs := F4B07M2.xs) certP02 F4B07M2.accepted
theorem unit8 : Done (tickets F4B07M0.block F4B07M0.xs) := done_all (b := F4B07M0.block) (xs := F4B07M0.xs) certP00 F4B07M0.accepted
theorem unit9 : Done (tickets F4B07M1.block F4B07M1.xs) := done_all (b := F4B07M1.block) (xs := F4B07M1.xs) certP01 F4B07M1.accepted
theorem unit10 : Done (tickets F4B36M2.block F4B36M2.xs) := done_all (b := F4B36M2.block) (xs := F4B36M2.xs) certP02 F4B36M2.accepted
theorem unit11 : Done (tickets F4B36M0.block F4B36M0.xs) := done_all (b := F4B36M0.block) (xs := F4B36M0.xs) certP00 F4B36M0.accepted
theorem unit12 : Done (tickets F4B36M1.block F4B36M1.xs) := done_all (b := F4B36M1.block) (xs := F4B36M1.xs) certP01 F4B36M1.accepted
theorem unit13 : Done (tickets F5B00M2.block F5B00M2.xs) := done_all (b := F5B00M2.block) (xs := F5B00M2.xs) certP02 F5B00M2.accepted
theorem unit14 : Done (tickets F5B00M0.block F5B00M0.xs) := done_all (b := F5B00M0.block) (xs := F5B00M0.xs) certP00 F5B00M0.accepted
theorem unit15 : Done (tickets F5B00M1.block F5B00M1.xs) := done_all (b := F5B00M1.block) (xs := F5B00M1.xs) certP01 F5B00M1.accepted
def members := (((((tickets F2B00M2.block F2B00M2.xs) ++ (tickets F3B00M2.block F3B00M2.xs)) ++ ((tickets F3B00M0.block F3B00M0.xs) ++ (tickets F3B00M1.block F3B00M1.xs))) ++ (((tickets F4B00M2.block F4B00M2.xs) ++ (tickets F4B00M0.block F4B00M0.xs)) ++ ((tickets F4B00M1.block F4B00M1.xs) ++ (tickets F4B07M2.block F4B07M2.xs)))) ++ ((((tickets F4B07M0.block F4B07M0.xs) ++ (tickets F4B07M1.block F4B07M1.xs)) ++ ((tickets F4B36M2.block F4B36M2.xs) ++ (tickets F4B36M0.block F4B36M0.xs))) ++ (((tickets F4B36M1.block F4B36M1.xs) ++ (tickets F5B00M2.block F5B00M2.xs)) ++ ((tickets F5B00M0.block F5B00M0.xs) ++ (tickets F5B00M1.block F5B00M1.xs)))))
theorem verified : Done members := (together (together (together (together unit0 unit1) (together unit2 unit3)) (together (together unit4 unit5) (together unit6 unit7))) (together (together (together unit8 unit9) (together unit10 unit11)) (together (together unit12 unit13) (together unit14 unit15))))
theorem count : members.length = 17330 := by
  simp only [members,tickets,List.length_append,List.length_map,F2B00M2.count, F3B00M2.count, F3B00M0.count, F3B00M1.count, F4B00M2.count, F4B00M0.count, F4B00M1.count, F4B07M2.count, F4B07M0.count, F4B07M1.count, F4B36M2.count, F4B36M0.count, F4B36M1.count, F5B00M2.count, F5B00M0.count, F5B00M1.count]
  <;> rfl
#print axioms verified
#print axioms count
end Thomson18.Whole.Factor.Permute.Vector.Eleven
