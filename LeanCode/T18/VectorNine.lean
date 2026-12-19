import T18.VectorFirst
import T18.VectorJobs.F5B06M2
import T18.VectorJobs.F5B06M0
import T18.VectorJobs.F5B06M1
import T18.VectorJobs.F5B07M2
import T18.VectorJobs.F5B07M0
import T18.VectorJobs.F5B07M1
import T18.VectorJobs.F5B08M2
import T18.VectorJobs.F5B08M0
import T18.VectorJobs.F5B08M1
import T18.VectorJobs.F5B09M2
import T18.VectorJobs.F5B09M0
import T18.VectorJobs.F5B09M1
import T18.VectorJobs.F5B10M2
import T18.VectorJobs.F5B10M0
import T18.VectorJobs.F5B10M1
import T18.VectorJobs.F5B11M2
import T18.VectorJobs.F5B11M0
import T18.VectorJobs.F5B11M1
import T18.VectorJobs.F5B12M2
import T18.VectorJobs.F5B12M0
import T18.VectorJobs.F5B12M1

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Nine
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
theorem unit0 : Done (tickets F5B06M2.block F5B06M2.xs) := done_all (b := F5B06M2.block) (xs := F5B06M2.xs) certP02 F5B06M2.accepted
theorem unit1 : Done (tickets F5B06M0.block F5B06M0.xs) := done_all (b := F5B06M0.block) (xs := F5B06M0.xs) certP00 F5B06M0.accepted
theorem unit2 : Done (tickets F5B06M1.block F5B06M1.xs) := done_all (b := F5B06M1.block) (xs := F5B06M1.xs) certP01 F5B06M1.accepted
theorem unit3 : Done (tickets F5B07M2.block F5B07M2.xs) := done_all (b := F5B07M2.block) (xs := F5B07M2.xs) certP02 F5B07M2.accepted
theorem unit4 : Done (tickets F5B07M0.block F5B07M0.xs) := done_all (b := F5B07M0.block) (xs := F5B07M0.xs) certP00 F5B07M0.accepted
theorem unit5 : Done (tickets F5B07M1.block F5B07M1.xs) := done_all (b := F5B07M1.block) (xs := F5B07M1.xs) certP01 F5B07M1.accepted
theorem unit6 : Done (tickets F5B08M2.block F5B08M2.xs) := done_all (b := F5B08M2.block) (xs := F5B08M2.xs) certP02 F5B08M2.accepted
theorem unit7 : Done (tickets F5B08M0.block F5B08M0.xs) := done_all (b := F5B08M0.block) (xs := F5B08M0.xs) certP00 F5B08M0.accepted
theorem unit8 : Done (tickets F5B08M1.block F5B08M1.xs) := done_all (b := F5B08M1.block) (xs := F5B08M1.xs) certP01 F5B08M1.accepted
theorem unit9 : Done (tickets F5B09M2.block F5B09M2.xs) := done_all (b := F5B09M2.block) (xs := F5B09M2.xs) certP02 F5B09M2.accepted
theorem unit10 : Done (tickets F5B09M0.block F5B09M0.xs) := done_all (b := F5B09M0.block) (xs := F5B09M0.xs) certP00 F5B09M0.accepted
theorem unit11 : Done (tickets F5B09M1.block F5B09M1.xs) := done_all (b := F5B09M1.block) (xs := F5B09M1.xs) certP01 F5B09M1.accepted
theorem unit12 : Done (tickets F5B10M2.block F5B10M2.xs) := done_all (b := F5B10M2.block) (xs := F5B10M2.xs) certP02 F5B10M2.accepted
theorem unit13 : Done (tickets F5B10M0.block F5B10M0.xs) := done_all (b := F5B10M0.block) (xs := F5B10M0.xs) certP00 F5B10M0.accepted
theorem unit14 : Done (tickets F5B10M1.block F5B10M1.xs) := done_all (b := F5B10M1.block) (xs := F5B10M1.xs) certP01 F5B10M1.accepted
theorem unit15 : Done (tickets F5B11M2.block F5B11M2.xs) := done_all (b := F5B11M2.block) (xs := F5B11M2.xs) certP02 F5B11M2.accepted
theorem unit16 : Done (tickets F5B11M0.block F5B11M0.xs) := done_all (b := F5B11M0.block) (xs := F5B11M0.xs) certP00 F5B11M0.accepted
theorem unit17 : Done (tickets F5B11M1.block F5B11M1.xs) := done_all (b := F5B11M1.block) (xs := F5B11M1.xs) certP01 F5B11M1.accepted
theorem unit18 : Done (tickets F5B12M2.block F5B12M2.xs) := done_all (b := F5B12M2.block) (xs := F5B12M2.xs) certP02 F5B12M2.accepted
theorem unit19 : Done (tickets F5B12M0.block F5B12M0.xs) := done_all (b := F5B12M0.block) (xs := F5B12M0.xs) certP00 F5B12M0.accepted
theorem unit20 : Done (tickets F5B12M1.block F5B12M1.xs) := done_all (b := F5B12M1.block) (xs := F5B12M1.xs) certP01 F5B12M1.accepted
def members := ((((((tickets F5B06M2.block F5B06M2.xs) ++ (tickets F5B06M0.block F5B06M0.xs)) ++ ((tickets F5B06M1.block F5B06M1.xs) ++ (tickets F5B07M2.block F5B07M2.xs))) ++ (((tickets F5B07M0.block F5B07M0.xs) ++ (tickets F5B07M1.block F5B07M1.xs)) ++ ((tickets F5B08M2.block F5B08M2.xs) ++ (tickets F5B08M0.block F5B08M0.xs)))) ++ ((((tickets F5B08M1.block F5B08M1.xs) ++ (tickets F5B09M2.block F5B09M2.xs)) ++ ((tickets F5B09M0.block F5B09M0.xs) ++ (tickets F5B09M1.block F5B09M1.xs))) ++ (((tickets F5B10M2.block F5B10M2.xs) ++ (tickets F5B10M0.block F5B10M0.xs)) ++ ((tickets F5B10M1.block F5B10M1.xs) ++ (tickets F5B11M2.block F5B11M2.xs))))) ++ ((((tickets F5B11M0.block F5B11M0.xs) ++ (tickets F5B11M1.block F5B11M1.xs)) ++ ((tickets F5B12M2.block F5B12M2.xs) ++ (tickets F5B12M0.block F5B12M0.xs))) ++ (tickets F5B12M1.block F5B12M1.xs)))
theorem verified : Done members := (together (together (together (together (together unit0 unit1) (together unit2 unit3)) (together (together unit4 unit5) (together unit6 unit7))) (together (together (together unit8 unit9) (together unit10 unit11)) (together (together unit12 unit13) (together unit14 unit15)))) (together (together (together unit16 unit17) (together unit18 unit19)) unit20))
theorem count : members.length = 16302 := by
  simp only [members,tickets,List.length_append,List.length_map,F5B06M2.count, F5B06M0.count, F5B06M1.count, F5B07M2.count, F5B07M0.count, F5B07M1.count, F5B08M2.count, F5B08M0.count, F5B08M1.count, F5B09M2.count, F5B09M0.count, F5B09M1.count, F5B10M2.count, F5B10M0.count, F5B10M1.count, F5B11M2.count, F5B11M0.count, F5B11M1.count, F5B12M2.count, F5B12M0.count, F5B12M1.count]
  <;> rfl
#print axioms verified
#print axioms count
end Thomson18.Whole.Factor.Permute.Vector.Nine
