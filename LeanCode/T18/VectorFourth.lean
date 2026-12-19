import T18.VectorFirst
import T18.VectorJobs.F4B01M2
import T18.VectorJobs.F4B01M0
import T18.VectorJobs.F4B01M1
import T18.VectorJobs.F4B02M2
import T18.VectorJobs.F4B02M0
import T18.VectorJobs.F4B02M1
import T18.VectorJobs.F4B03M2
import T18.VectorJobs.F4B03M0
import T18.VectorJobs.F4B03M1
import T18.VectorJobs.F4B04M2
import T18.VectorJobs.F4B04M0
import T18.VectorJobs.F4B04M1
import T18.VectorJobs.F4B05M2
import T18.VectorJobs.F4B05M0
import T18.VectorJobs.F4B05M1
import T18.VectorJobs.F4B06M2
import T18.VectorJobs.F4B06M0
import T18.VectorJobs.F4B06M1
import T18.VectorJobs.F4B38M2
import T18.VectorJobs.F4B38M0
import T18.VectorJobs.F4B38M1
import T18.VectorJobs.F4B39M2
import T18.VectorJobs.F4B39M0
import T18.VectorJobs.F4B39M1
import T18.VectorJobs.F4B40M2

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Fourth
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
theorem unit0 : Done (tickets F4B01M2.block F4B01M2.xs) := done_all (b := F4B01M2.block) (xs := F4B01M2.xs) certP02 F4B01M2.accepted
theorem unit1 : Done (tickets F4B01M0.block F4B01M0.xs) := done_all (b := F4B01M0.block) (xs := F4B01M0.xs) certP00 F4B01M0.accepted
theorem unit2 : Done (tickets F4B01M1.block F4B01M1.xs) := done_all (b := F4B01M1.block) (xs := F4B01M1.xs) certP01 F4B01M1.accepted
theorem unit3 : Done (tickets F4B02M2.block F4B02M2.xs) := done_all (b := F4B02M2.block) (xs := F4B02M2.xs) certP02 F4B02M2.accepted
theorem unit4 : Done (tickets F4B02M0.block F4B02M0.xs) := done_all (b := F4B02M0.block) (xs := F4B02M0.xs) certP00 F4B02M0.accepted
theorem unit5 : Done (tickets F4B02M1.block F4B02M1.xs) := done_all (b := F4B02M1.block) (xs := F4B02M1.xs) certP01 F4B02M1.accepted
theorem unit6 : Done (tickets F4B03M2.block F4B03M2.xs) := done_all (b := F4B03M2.block) (xs := F4B03M2.xs) certP02 F4B03M2.accepted
theorem unit7 : Done (tickets F4B03M0.block F4B03M0.xs) := done_all (b := F4B03M0.block) (xs := F4B03M0.xs) certP00 F4B03M0.accepted
theorem unit8 : Done (tickets F4B03M1.block F4B03M1.xs) := done_all (b := F4B03M1.block) (xs := F4B03M1.xs) certP01 F4B03M1.accepted
theorem unit9 : Done (tickets F4B04M2.block F4B04M2.xs) := done_all (b := F4B04M2.block) (xs := F4B04M2.xs) certP02 F4B04M2.accepted
theorem unit10 : Done (tickets F4B04M0.block F4B04M0.xs) := done_all (b := F4B04M0.block) (xs := F4B04M0.xs) certP00 F4B04M0.accepted
theorem unit11 : Done (tickets F4B04M1.block F4B04M1.xs) := done_all (b := F4B04M1.block) (xs := F4B04M1.xs) certP01 F4B04M1.accepted
theorem unit12 : Done (tickets F4B05M2.block F4B05M2.xs) := done_all (b := F4B05M2.block) (xs := F4B05M2.xs) certP02 F4B05M2.accepted
theorem unit13 : Done (tickets F4B05M0.block F4B05M0.xs) := done_all (b := F4B05M0.block) (xs := F4B05M0.xs) certP00 F4B05M0.accepted
theorem unit14 : Done (tickets F4B05M1.block F4B05M1.xs) := done_all (b := F4B05M1.block) (xs := F4B05M1.xs) certP01 F4B05M1.accepted
theorem unit15 : Done (tickets F4B06M2.block F4B06M2.xs) := done_all (b := F4B06M2.block) (xs := F4B06M2.xs) certP02 F4B06M2.accepted
theorem unit16 : Done (tickets F4B06M0.block F4B06M0.xs) := done_all (b := F4B06M0.block) (xs := F4B06M0.xs) certP00 F4B06M0.accepted
theorem unit17 : Done (tickets F4B06M1.block F4B06M1.xs) := done_all (b := F4B06M1.block) (xs := F4B06M1.xs) certP01 F4B06M1.accepted
theorem unit18 : Done (tickets F4B38M2.block F4B38M2.xs) := done_all (b := F4B38M2.block) (xs := F4B38M2.xs) certP02 F4B38M2.accepted
theorem unit19 : Done (tickets F4B38M0.block F4B38M0.xs) := done_all (b := F4B38M0.block) (xs := F4B38M0.xs) certP00 F4B38M0.accepted
theorem unit20 : Done (tickets F4B38M1.block F4B38M1.xs) := done_all (b := F4B38M1.block) (xs := F4B38M1.xs) certP01 F4B38M1.accepted
theorem unit21 : Done (tickets F4B39M2.block F4B39M2.xs) := done_all (b := F4B39M2.block) (xs := F4B39M2.xs) certP02 F4B39M2.accepted
theorem unit22 : Done (tickets F4B39M0.block F4B39M0.xs) := done_all (b := F4B39M0.block) (xs := F4B39M0.xs) certP00 F4B39M0.accepted
theorem unit23 : Done (tickets F4B39M1.block F4B39M1.xs) := done_all (b := F4B39M1.block) (xs := F4B39M1.xs) certP01 F4B39M1.accepted
theorem unit24 : Done (tickets F4B40M2.block F4B40M2.xs) := done_all (b := F4B40M2.block) (xs := F4B40M2.xs) certP02 F4B40M2.accepted
def members := ((((((tickets F4B01M2.block F4B01M2.xs) ++ (tickets F4B01M0.block F4B01M0.xs)) ++ ((tickets F4B01M1.block F4B01M1.xs) ++ (tickets F4B02M2.block F4B02M2.xs))) ++ (((tickets F4B02M0.block F4B02M0.xs) ++ (tickets F4B02M1.block F4B02M1.xs)) ++ ((tickets F4B03M2.block F4B03M2.xs) ++ (tickets F4B03M0.block F4B03M0.xs)))) ++ ((((tickets F4B03M1.block F4B03M1.xs) ++ (tickets F4B04M2.block F4B04M2.xs)) ++ ((tickets F4B04M0.block F4B04M0.xs) ++ (tickets F4B04M1.block F4B04M1.xs))) ++ (((tickets F4B05M2.block F4B05M2.xs) ++ (tickets F4B05M0.block F4B05M0.xs)) ++ ((tickets F4B05M1.block F4B05M1.xs) ++ (tickets F4B06M2.block F4B06M2.xs))))) ++ (((((tickets F4B06M0.block F4B06M0.xs) ++ (tickets F4B06M1.block F4B06M1.xs)) ++ ((tickets F4B38M2.block F4B38M2.xs) ++ (tickets F4B38M0.block F4B38M0.xs))) ++ (((tickets F4B38M1.block F4B38M1.xs) ++ (tickets F4B39M2.block F4B39M2.xs)) ++ ((tickets F4B39M0.block F4B39M0.xs) ++ (tickets F4B39M1.block F4B39M1.xs)))) ++ (tickets F4B40M2.block F4B40M2.xs)))
theorem verified : Done members := (together (together (together (together (together unit0 unit1) (together unit2 unit3)) (together (together unit4 unit5) (together unit6 unit7))) (together (together (together unit8 unit9) (together unit10 unit11)) (together (together unit12 unit13) (together unit14 unit15)))) (together (together (together (together unit16 unit17) (together unit18 unit19)) (together (together unit20 unit21) (together unit22 unit23))) unit24))
theorem count : members.length = 30116 := by
  simp only [members,tickets,List.length_append,List.length_map,F4B01M2.count, F4B01M0.count, F4B01M1.count, F4B02M2.count, F4B02M0.count, F4B02M1.count, F4B03M2.count, F4B03M0.count, F4B03M1.count, F4B04M2.count, F4B04M0.count, F4B04M1.count, F4B05M2.count, F4B05M0.count, F4B05M1.count, F4B06M2.count, F4B06M0.count, F4B06M1.count, F4B38M2.count, F4B38M0.count, F4B38M1.count, F4B39M2.count, F4B39M0.count, F4B39M1.count, F4B40M2.count]
  <;> rfl
#print axioms verified
#print axioms count
end Thomson18.Whole.Factor.Permute.Vector.Fourth
