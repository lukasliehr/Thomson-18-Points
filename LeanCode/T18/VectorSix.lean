import T18.VectorFirst
import T18.VectorJobs.F4B09M2
import T18.VectorJobs.F4B09M0
import T18.VectorJobs.F4B09M1
import T18.VectorJobs.F4B10M2
import T18.VectorJobs.F4B10M0
import T18.VectorJobs.F4B11M2
import T18.VectorJobs.F4B11M0
import T18.VectorJobs.F4B11M1
import T18.VectorJobs.F4B12M2
import T18.VectorJobs.F4B12M0
import T18.VectorJobs.F4B12M1
import T18.VectorJobs.F4B13M2
import T18.VectorJobs.F4B13M0
import T18.VectorJobs.F4B13M1
import T18.VectorJobs.F4B14M2
import T18.VectorJobs.F4B14M0
import T18.VectorJobs.F4B14M1
import T18.VectorJobs.F4B15M2
import T18.VectorJobs.F4B15M0
import T18.VectorJobs.F4B15M1

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Six
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
theorem unit0 : Done (tickets F4B09M2.block F4B09M2.xs) := done_all (b := F4B09M2.block) (xs := F4B09M2.xs) certP02 F4B09M2.accepted
theorem unit1 : Done (tickets F4B09M0.block F4B09M0.xs) := done_all (b := F4B09M0.block) (xs := F4B09M0.xs) certP00 F4B09M0.accepted
theorem unit2 : Done (tickets F4B09M1.block F4B09M1.xs) := done_all (b := F4B09M1.block) (xs := F4B09M1.xs) certP01 F4B09M1.accepted
theorem unit3 : Done (tickets F4B10M2.block F4B10M2.xs) := done_all (b := F4B10M2.block) (xs := F4B10M2.xs) certP02 F4B10M2.accepted
theorem unit4 : Done (tickets F4B10M0.block F4B10M0.xs) := done_all (b := F4B10M0.block) (xs := F4B10M0.xs) certP00 F4B10M0.accepted
theorem unit5 : Done (tickets F4B11M2.block F4B11M2.xs) := done_all (b := F4B11M2.block) (xs := F4B11M2.xs) certP02 F4B11M2.accepted
theorem unit6 : Done (tickets F4B11M0.block F4B11M0.xs) := done_all (b := F4B11M0.block) (xs := F4B11M0.xs) certP00 F4B11M0.accepted
theorem unit7 : Done (tickets F4B11M1.block F4B11M1.xs) := done_all (b := F4B11M1.block) (xs := F4B11M1.xs) certP01 F4B11M1.accepted
theorem unit8 : Done (tickets F4B12M2.block F4B12M2.xs) := done_all (b := F4B12M2.block) (xs := F4B12M2.xs) certP02 F4B12M2.accepted
theorem unit9 : Done (tickets F4B12M0.block F4B12M0.xs) := done_all (b := F4B12M0.block) (xs := F4B12M0.xs) certP00 F4B12M0.accepted
theorem unit10 : Done (tickets F4B12M1.block F4B12M1.xs) := done_all (b := F4B12M1.block) (xs := F4B12M1.xs) certP01 F4B12M1.accepted
theorem unit11 : Done (tickets F4B13M2.block F4B13M2.xs) := done_all (b := F4B13M2.block) (xs := F4B13M2.xs) certP02 F4B13M2.accepted
theorem unit12 : Done (tickets F4B13M0.block F4B13M0.xs) := done_all (b := F4B13M0.block) (xs := F4B13M0.xs) certP00 F4B13M0.accepted
theorem unit13 : Done (tickets F4B13M1.block F4B13M1.xs) := done_all (b := F4B13M1.block) (xs := F4B13M1.xs) certP01 F4B13M1.accepted
theorem unit14 : Done (tickets F4B14M2.block F4B14M2.xs) := done_all (b := F4B14M2.block) (xs := F4B14M2.xs) certP02 F4B14M2.accepted
theorem unit15 : Done (tickets F4B14M0.block F4B14M0.xs) := done_all (b := F4B14M0.block) (xs := F4B14M0.xs) certP00 F4B14M0.accepted
theorem unit16 : Done (tickets F4B14M1.block F4B14M1.xs) := done_all (b := F4B14M1.block) (xs := F4B14M1.xs) certP01 F4B14M1.accepted
theorem unit17 : Done (tickets F4B15M2.block F4B15M2.xs) := done_all (b := F4B15M2.block) (xs := F4B15M2.xs) certP02 F4B15M2.accepted
theorem unit18 : Done (tickets F4B15M0.block F4B15M0.xs) := done_all (b := F4B15M0.block) (xs := F4B15M0.xs) certP00 F4B15M0.accepted
theorem unit19 : Done (tickets F4B15M1.block F4B15M1.xs) := done_all (b := F4B15M1.block) (xs := F4B15M1.xs) certP01 F4B15M1.accepted
def members := ((((((tickets F4B09M2.block F4B09M2.xs) ++ (tickets F4B09M0.block F4B09M0.xs)) ++ ((tickets F4B09M1.block F4B09M1.xs) ++ (tickets F4B10M2.block F4B10M2.xs))) ++ (((tickets F4B10M0.block F4B10M0.xs) ++ (tickets F4B11M2.block F4B11M2.xs)) ++ ((tickets F4B11M0.block F4B11M0.xs) ++ (tickets F4B11M1.block F4B11M1.xs)))) ++ ((((tickets F4B12M2.block F4B12M2.xs) ++ (tickets F4B12M0.block F4B12M0.xs)) ++ ((tickets F4B12M1.block F4B12M1.xs) ++ (tickets F4B13M2.block F4B13M2.xs))) ++ (((tickets F4B13M0.block F4B13M0.xs) ++ (tickets F4B13M1.block F4B13M1.xs)) ++ ((tickets F4B14M2.block F4B14M2.xs) ++ (tickets F4B14M0.block F4B14M0.xs))))) ++ (((tickets F4B14M1.block F4B14M1.xs) ++ (tickets F4B15M2.block F4B15M2.xs)) ++ ((tickets F4B15M0.block F4B15M0.xs) ++ (tickets F4B15M1.block F4B15M1.xs))))
theorem verified : Done members := (together (together (together (together (together unit0 unit1) (together unit2 unit3)) (together (together unit4 unit5) (together unit6 unit7))) (together (together (together unit8 unit9) (together unit10 unit11)) (together (together unit12 unit13) (together unit14 unit15)))) (together (together unit16 unit17) (together unit18 unit19)))
theorem count : members.length = 17560 := by
  simp only [members,tickets,List.length_append,List.length_map,F4B09M2.count, F4B09M0.count, F4B09M1.count, F4B10M2.count, F4B10M0.count, F4B11M2.count, F4B11M0.count, F4B11M1.count, F4B12M2.count, F4B12M0.count, F4B12M1.count, F4B13M2.count, F4B13M0.count, F4B13M1.count, F4B14M2.count, F4B14M0.count, F4B14M1.count, F4B15M2.count, F4B15M0.count, F4B15M1.count]
  <;> rfl
#print axioms verified
#print axioms count
end Thomson18.Whole.Factor.Permute.Vector.Six
