import T18.VectorFirst
import T18.VectorJobs.F3B01M2
import T18.VectorJobs.F3B01M0
import T18.VectorJobs.F3B02M2
import T18.VectorJobs.F3B02M0
import T18.VectorJobs.F3B02M1
import T18.VectorJobs.F3B03M2
import T18.VectorJobs.F3B03M0
import T18.VectorJobs.F3B04M2
import T18.VectorJobs.F3B04M0
import T18.VectorJobs.F3B04M1
import T18.VectorJobs.F3B05M2
import T18.VectorJobs.F3B05M0
import T18.VectorJobs.F3B05M1
import T18.VectorJobs.F3B07M2
import T18.VectorJobs.F3B07M0
import T18.VectorJobs.F3B08M2
import T18.VectorJobs.F3B08M0
import T18.VectorJobs.F3B08M1
import T18.VectorJobs.F3B09M2
import T18.VectorJobs.F3B09M0
import T18.VectorJobs.F3B09M1
import T18.VectorJobs.F3B10M2
import T18.VectorJobs.F3B10M0
import T18.VectorJobs.F3B11M2
import T18.VectorJobs.F3B11M0
import T18.VectorJobs.F3B11M1

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Third
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
theorem unit0 : Done (tickets F3B01M2.block F3B01M2.xs) := done_all (b := F3B01M2.block) (xs := F3B01M2.xs) certP02 F3B01M2.accepted
theorem unit1 : Done (tickets F3B01M0.block F3B01M0.xs) := done_all (b := F3B01M0.block) (xs := F3B01M0.xs) certP00 F3B01M0.accepted
theorem unit2 : Done (tickets F3B02M2.block F3B02M2.xs) := done_all (b := F3B02M2.block) (xs := F3B02M2.xs) certP02 F3B02M2.accepted
theorem unit3 : Done (tickets F3B02M0.block F3B02M0.xs) := done_all (b := F3B02M0.block) (xs := F3B02M0.xs) certP00 F3B02M0.accepted
theorem unit4 : Done (tickets F3B02M1.block F3B02M1.xs) := done_all (b := F3B02M1.block) (xs := F3B02M1.xs) certP01 F3B02M1.accepted
theorem unit5 : Done (tickets F3B03M2.block F3B03M2.xs) := done_all (b := F3B03M2.block) (xs := F3B03M2.xs) certP02 F3B03M2.accepted
theorem unit6 : Done (tickets F3B03M0.block F3B03M0.xs) := done_all (b := F3B03M0.block) (xs := F3B03M0.xs) certP00 F3B03M0.accepted
theorem unit7 : Done (tickets F3B04M2.block F3B04M2.xs) := done_all (b := F3B04M2.block) (xs := F3B04M2.xs) certP02 F3B04M2.accepted
theorem unit8 : Done (tickets F3B04M0.block F3B04M0.xs) := done_all (b := F3B04M0.block) (xs := F3B04M0.xs) certP00 F3B04M0.accepted
theorem unit9 : Done (tickets F3B04M1.block F3B04M1.xs) := done_all (b := F3B04M1.block) (xs := F3B04M1.xs) certP01 F3B04M1.accepted
theorem unit10 : Done (tickets F3B05M2.block F3B05M2.xs) := done_all (b := F3B05M2.block) (xs := F3B05M2.xs) certP02 F3B05M2.accepted
theorem unit11 : Done (tickets F3B05M0.block F3B05M0.xs) := done_all (b := F3B05M0.block) (xs := F3B05M0.xs) certP00 F3B05M0.accepted
theorem unit12 : Done (tickets F3B05M1.block F3B05M1.xs) := done_all (b := F3B05M1.block) (xs := F3B05M1.xs) certP01 F3B05M1.accepted
theorem unit13 : Done (tickets F3B07M2.block F3B07M2.xs) := done_all (b := F3B07M2.block) (xs := F3B07M2.xs) certP02 F3B07M2.accepted
theorem unit14 : Done (tickets F3B07M0.block F3B07M0.xs) := done_all (b := F3B07M0.block) (xs := F3B07M0.xs) certP00 F3B07M0.accepted
theorem unit15 : Done (tickets F3B08M2.block F3B08M2.xs) := done_all (b := F3B08M2.block) (xs := F3B08M2.xs) certP02 F3B08M2.accepted
theorem unit16 : Done (tickets F3B08M0.block F3B08M0.xs) := done_all (b := F3B08M0.block) (xs := F3B08M0.xs) certP00 F3B08M0.accepted
theorem unit17 : Done (tickets F3B08M1.block F3B08M1.xs) := done_all (b := F3B08M1.block) (xs := F3B08M1.xs) certP01 F3B08M1.accepted
theorem unit18 : Done (tickets F3B09M2.block F3B09M2.xs) := done_all (b := F3B09M2.block) (xs := F3B09M2.xs) certP02 F3B09M2.accepted
theorem unit19 : Done (tickets F3B09M0.block F3B09M0.xs) := done_all (b := F3B09M0.block) (xs := F3B09M0.xs) certP00 F3B09M0.accepted
theorem unit20 : Done (tickets F3B09M1.block F3B09M1.xs) := done_all (b := F3B09M1.block) (xs := F3B09M1.xs) certP01 F3B09M1.accepted
theorem unit21 : Done (tickets F3B10M2.block F3B10M2.xs) := done_all (b := F3B10M2.block) (xs := F3B10M2.xs) certP02 F3B10M2.accepted
theorem unit22 : Done (tickets F3B10M0.block F3B10M0.xs) := done_all (b := F3B10M0.block) (xs := F3B10M0.xs) certP00 F3B10M0.accepted
theorem unit23 : Done (tickets F3B11M2.block F3B11M2.xs) := done_all (b := F3B11M2.block) (xs := F3B11M2.xs) certP02 F3B11M2.accepted
theorem unit24 : Done (tickets F3B11M0.block F3B11M0.xs) := done_all (b := F3B11M0.block) (xs := F3B11M0.xs) certP00 F3B11M0.accepted
theorem unit25 : Done (tickets F3B11M1.block F3B11M1.xs) := done_all (b := F3B11M1.block) (xs := F3B11M1.xs) certP01 F3B11M1.accepted
def members := ((((((tickets F3B01M2.block F3B01M2.xs) ++ (tickets F3B01M0.block F3B01M0.xs)) ++ ((tickets F3B02M2.block F3B02M2.xs) ++ (tickets F3B02M0.block F3B02M0.xs))) ++ (((tickets F3B02M1.block F3B02M1.xs) ++ (tickets F3B03M2.block F3B03M2.xs)) ++ ((tickets F3B03M0.block F3B03M0.xs) ++ (tickets F3B04M2.block F3B04M2.xs)))) ++ ((((tickets F3B04M0.block F3B04M0.xs) ++ (tickets F3B04M1.block F3B04M1.xs)) ++ ((tickets F3B05M2.block F3B05M2.xs) ++ (tickets F3B05M0.block F3B05M0.xs))) ++ (((tickets F3B05M1.block F3B05M1.xs) ++ (tickets F3B07M2.block F3B07M2.xs)) ++ ((tickets F3B07M0.block F3B07M0.xs) ++ (tickets F3B08M2.block F3B08M2.xs))))) ++ (((((tickets F3B08M0.block F3B08M0.xs) ++ (tickets F3B08M1.block F3B08M1.xs)) ++ ((tickets F3B09M2.block F3B09M2.xs) ++ (tickets F3B09M0.block F3B09M0.xs))) ++ (((tickets F3B09M1.block F3B09M1.xs) ++ (tickets F3B10M2.block F3B10M2.xs)) ++ ((tickets F3B10M0.block F3B10M0.xs) ++ (tickets F3B11M2.block F3B11M2.xs)))) ++ ((tickets F3B11M0.block F3B11M0.xs) ++ (tickets F3B11M1.block F3B11M1.xs))))
theorem verified : Done members := (together (together (together (together (together unit0 unit1) (together unit2 unit3)) (together (together unit4 unit5) (together unit6 unit7))) (together (together (together unit8 unit9) (together unit10 unit11)) (together (together unit12 unit13) (together unit14 unit15)))) (together (together (together (together unit16 unit17) (together unit18 unit19)) (together (together unit20 unit21) (together unit22 unit23))) (together unit24 unit25)))
theorem count : members.length = 36373 := by
  simp only [members,tickets,List.length_append,List.length_map,F3B01M2.count, F3B01M0.count, F3B02M2.count, F3B02M0.count, F3B02M1.count, F3B03M2.count, F3B03M0.count, F3B04M2.count, F3B04M0.count, F3B04M1.count, F3B05M2.count, F3B05M0.count, F3B05M1.count, F3B07M2.count, F3B07M0.count, F3B08M2.count, F3B08M0.count, F3B08M1.count, F3B09M2.count, F3B09M0.count, F3B09M1.count, F3B10M2.count, F3B10M0.count, F3B11M2.count, F3B11M0.count, F3B11M1.count]
  <;> rfl
#print axioms verified
#print axioms count
end Thomson18.Whole.Factor.Permute.Vector.Third
