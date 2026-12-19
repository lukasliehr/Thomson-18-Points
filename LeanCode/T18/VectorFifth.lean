import T18.VectorFirst
import T18.VectorJobs.F5B01M2
import T18.VectorJobs.F5B01M0
import T18.VectorJobs.F5B01M1
import T18.VectorJobs.F5B02M2
import T18.VectorJobs.F5B02M0
import T18.VectorJobs.F5B02M1
import T18.VectorJobs.F5B03M2
import T18.VectorJobs.F5B03M0
import T18.VectorJobs.F5B03M1
import T18.VectorJobs.F5B04M2
import T18.VectorJobs.F5B04M0
import T18.VectorJobs.F5B04M1
import T18.VectorJobs.F5B21M2
import T18.VectorJobs.F5B21M0
import T18.VectorJobs.F5B21M1
import T18.VectorJobs.F5B23M2
import T18.VectorJobs.F5B23M0
import T18.VectorJobs.F5B23M1
import T18.VectorJobs.F5B24M2
import T18.VectorJobs.F5B24M0
import T18.VectorJobs.F5B24M1
import T18.VectorJobs.F5B25M2
import T18.VectorJobs.F5B25M0

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Fifth
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
theorem unit0 : Done (tickets F5B01M2.block F5B01M2.xs) := done_all (b := F5B01M2.block) (xs := F5B01M2.xs) certP02 F5B01M2.accepted
theorem unit1 : Done (tickets F5B01M0.block F5B01M0.xs) := done_all (b := F5B01M0.block) (xs := F5B01M0.xs) certP00 F5B01M0.accepted
theorem unit2 : Done (tickets F5B01M1.block F5B01M1.xs) := done_all (b := F5B01M1.block) (xs := F5B01M1.xs) certP01 F5B01M1.accepted
theorem unit3 : Done (tickets F5B02M2.block F5B02M2.xs) := done_all (b := F5B02M2.block) (xs := F5B02M2.xs) certP02 F5B02M2.accepted
theorem unit4 : Done (tickets F5B02M0.block F5B02M0.xs) := done_all (b := F5B02M0.block) (xs := F5B02M0.xs) certP00 F5B02M0.accepted
theorem unit5 : Done (tickets F5B02M1.block F5B02M1.xs) := done_all (b := F5B02M1.block) (xs := F5B02M1.xs) certP01 F5B02M1.accepted
theorem unit6 : Done (tickets F5B03M2.block F5B03M2.xs) := done_all (b := F5B03M2.block) (xs := F5B03M2.xs) certP02 F5B03M2.accepted
theorem unit7 : Done (tickets F5B03M0.block F5B03M0.xs) := done_all (b := F5B03M0.block) (xs := F5B03M0.xs) certP00 F5B03M0.accepted
theorem unit8 : Done (tickets F5B03M1.block F5B03M1.xs) := done_all (b := F5B03M1.block) (xs := F5B03M1.xs) certP01 F5B03M1.accepted
theorem unit9 : Done (tickets F5B04M2.block F5B04M2.xs) := done_all (b := F5B04M2.block) (xs := F5B04M2.xs) certP02 F5B04M2.accepted
theorem unit10 : Done (tickets F5B04M0.block F5B04M0.xs) := done_all (b := F5B04M0.block) (xs := F5B04M0.xs) certP00 F5B04M0.accepted
theorem unit11 : Done (tickets F5B04M1.block F5B04M1.xs) := done_all (b := F5B04M1.block) (xs := F5B04M1.xs) certP01 F5B04M1.accepted
theorem unit12 : Done (tickets F5B21M2.block F5B21M2.xs) := done_all (b := F5B21M2.block) (xs := F5B21M2.xs) certP02 F5B21M2.accepted
theorem unit13 : Done (tickets F5B21M0.block F5B21M0.xs) := done_all (b := F5B21M0.block) (xs := F5B21M0.xs) certP00 F5B21M0.accepted
theorem unit14 : Done (tickets F5B21M1.block F5B21M1.xs) := done_all (b := F5B21M1.block) (xs := F5B21M1.xs) certP01 F5B21M1.accepted
theorem unit15 : Done (tickets F5B23M2.block F5B23M2.xs) := done_all (b := F5B23M2.block) (xs := F5B23M2.xs) certP02 F5B23M2.accepted
theorem unit16 : Done (tickets F5B23M0.block F5B23M0.xs) := done_all (b := F5B23M0.block) (xs := F5B23M0.xs) certP00 F5B23M0.accepted
theorem unit17 : Done (tickets F5B23M1.block F5B23M1.xs) := done_all (b := F5B23M1.block) (xs := F5B23M1.xs) certP01 F5B23M1.accepted
theorem unit18 : Done (tickets F5B24M2.block F5B24M2.xs) := done_all (b := F5B24M2.block) (xs := F5B24M2.xs) certP02 F5B24M2.accepted
theorem unit19 : Done (tickets F5B24M0.block F5B24M0.xs) := done_all (b := F5B24M0.block) (xs := F5B24M0.xs) certP00 F5B24M0.accepted
theorem unit20 : Done (tickets F5B24M1.block F5B24M1.xs) := done_all (b := F5B24M1.block) (xs := F5B24M1.xs) certP01 F5B24M1.accepted
theorem unit21 : Done (tickets F5B25M2.block F5B25M2.xs) := done_all (b := F5B25M2.block) (xs := F5B25M2.xs) certP02 F5B25M2.accepted
theorem unit22 : Done (tickets F5B25M0.block F5B25M0.xs) := done_all (b := F5B25M0.block) (xs := F5B25M0.xs) certP00 F5B25M0.accepted
def members := ((((((tickets F5B01M2.block F5B01M2.xs) ++ (tickets F5B01M0.block F5B01M0.xs)) ++ ((tickets F5B01M1.block F5B01M1.xs) ++ (tickets F5B02M2.block F5B02M2.xs))) ++ (((tickets F5B02M0.block F5B02M0.xs) ++ (tickets F5B02M1.block F5B02M1.xs)) ++ ((tickets F5B03M2.block F5B03M2.xs) ++ (tickets F5B03M0.block F5B03M0.xs)))) ++ ((((tickets F5B03M1.block F5B03M1.xs) ++ (tickets F5B04M2.block F5B04M2.xs)) ++ ((tickets F5B04M0.block F5B04M0.xs) ++ (tickets F5B04M1.block F5B04M1.xs))) ++ (((tickets F5B21M2.block F5B21M2.xs) ++ (tickets F5B21M0.block F5B21M0.xs)) ++ ((tickets F5B21M1.block F5B21M1.xs) ++ (tickets F5B23M2.block F5B23M2.xs))))) ++ ((((tickets F5B23M0.block F5B23M0.xs) ++ (tickets F5B23M1.block F5B23M1.xs)) ++ ((tickets F5B24M2.block F5B24M2.xs) ++ (tickets F5B24M0.block F5B24M0.xs))) ++ (((tickets F5B24M1.block F5B24M1.xs) ++ (tickets F5B25M2.block F5B25M2.xs)) ++ (tickets F5B25M0.block F5B25M0.xs))))
theorem verified : Done members := (together (together (together (together (together unit0 unit1) (together unit2 unit3)) (together (together unit4 unit5) (together unit6 unit7))) (together (together (together unit8 unit9) (together unit10 unit11)) (together (together unit12 unit13) (together unit14 unit15)))) (together (together (together unit16 unit17) (together unit18 unit19)) (together (together unit20 unit21) unit22)))
theorem count : members.length = 24026 := by
  simp only [members,tickets,List.length_append,List.length_map,F5B01M2.count, F5B01M0.count, F5B01M1.count, F5B02M2.count, F5B02M0.count, F5B02M1.count, F5B03M2.count, F5B03M0.count, F5B03M1.count, F5B04M2.count, F5B04M0.count, F5B04M1.count, F5B21M2.count, F5B21M0.count, F5B21M1.count, F5B23M2.count, F5B23M0.count, F5B23M1.count, F5B24M2.count, F5B24M0.count, F5B24M1.count, F5B25M2.count, F5B25M0.count]
  <;> rfl
#print axioms verified
#print axioms count
end Thomson18.Whole.Factor.Permute.Vector.Fifth
