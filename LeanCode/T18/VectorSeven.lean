import T18.VectorFirst
import T18.VectorJobs.F4B17M2
import T18.VectorJobs.F4B17M0
import T18.VectorJobs.F4B17M1
import T18.VectorJobs.F4B18M2
import T18.VectorJobs.F4B18M0
import T18.VectorJobs.F4B18M1
import T18.VectorJobs.F4B19M2
import T18.VectorJobs.F4B19M0
import T18.VectorJobs.F4B19M1
import T18.VectorJobs.F4B20M2
import T18.VectorJobs.F4B20M0
import T18.VectorJobs.F4B20M1
import T18.VectorJobs.F4B21M2
import T18.VectorJobs.F4B21M0
import T18.VectorJobs.F4B21M1
import T18.VectorJobs.F4B22M2
import T18.VectorJobs.F4B22M0
import T18.VectorJobs.F4B22M1
import T18.VectorJobs.F4B23M2
import T18.VectorJobs.F4B23M0
import T18.VectorJobs.F4B23M1
import T18.VectorJobs.F4B24M2
import T18.VectorJobs.F4B24M0
import T18.VectorJobs.F4B24M1
import T18.VectorJobs.F4B25M2
import T18.VectorJobs.F4B25M0
import T18.VectorJobs.F4B25M1

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Seven
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
theorem unit0 : Done (tickets F4B17M2.block F4B17M2.xs) := done_all (b := F4B17M2.block) (xs := F4B17M2.xs) certP02 F4B17M2.accepted
theorem unit1 : Done (tickets F4B17M0.block F4B17M0.xs) := done_all (b := F4B17M0.block) (xs := F4B17M0.xs) certP00 F4B17M0.accepted
theorem unit2 : Done (tickets F4B17M1.block F4B17M1.xs) := done_all (b := F4B17M1.block) (xs := F4B17M1.xs) certP01 F4B17M1.accepted
theorem unit3 : Done (tickets F4B18M2.block F4B18M2.xs) := done_all (b := F4B18M2.block) (xs := F4B18M2.xs) certP02 F4B18M2.accepted
theorem unit4 : Done (tickets F4B18M0.block F4B18M0.xs) := done_all (b := F4B18M0.block) (xs := F4B18M0.xs) certP00 F4B18M0.accepted
theorem unit5 : Done (tickets F4B18M1.block F4B18M1.xs) := done_all (b := F4B18M1.block) (xs := F4B18M1.xs) certP01 F4B18M1.accepted
theorem unit6 : Done (tickets F4B19M2.block F4B19M2.xs) := done_all (b := F4B19M2.block) (xs := F4B19M2.xs) certP02 F4B19M2.accepted
theorem unit7 : Done (tickets F4B19M0.block F4B19M0.xs) := done_all (b := F4B19M0.block) (xs := F4B19M0.xs) certP00 F4B19M0.accepted
theorem unit8 : Done (tickets F4B19M1.block F4B19M1.xs) := done_all (b := F4B19M1.block) (xs := F4B19M1.xs) certP01 F4B19M1.accepted
theorem unit9 : Done (tickets F4B20M2.block F4B20M2.xs) := done_all (b := F4B20M2.block) (xs := F4B20M2.xs) certP02 F4B20M2.accepted
theorem unit10 : Done (tickets F4B20M0.block F4B20M0.xs) := done_all (b := F4B20M0.block) (xs := F4B20M0.xs) certP00 F4B20M0.accepted
theorem unit11 : Done (tickets F4B20M1.block F4B20M1.xs) := done_all (b := F4B20M1.block) (xs := F4B20M1.xs) certP01 F4B20M1.accepted
theorem unit12 : Done (tickets F4B21M2.block F4B21M2.xs) := done_all (b := F4B21M2.block) (xs := F4B21M2.xs) certP02 F4B21M2.accepted
theorem unit13 : Done (tickets F4B21M0.block F4B21M0.xs) := done_all (b := F4B21M0.block) (xs := F4B21M0.xs) certP00 F4B21M0.accepted
theorem unit14 : Done (tickets F4B21M1.block F4B21M1.xs) := done_all (b := F4B21M1.block) (xs := F4B21M1.xs) certP01 F4B21M1.accepted
theorem unit15 : Done (tickets F4B22M2.block F4B22M2.xs) := done_all (b := F4B22M2.block) (xs := F4B22M2.xs) certP02 F4B22M2.accepted
theorem unit16 : Done (tickets F4B22M0.block F4B22M0.xs) := done_all (b := F4B22M0.block) (xs := F4B22M0.xs) certP00 F4B22M0.accepted
theorem unit17 : Done (tickets F4B22M1.block F4B22M1.xs) := done_all (b := F4B22M1.block) (xs := F4B22M1.xs) certP01 F4B22M1.accepted
theorem unit18 : Done (tickets F4B23M2.block F4B23M2.xs) := done_all (b := F4B23M2.block) (xs := F4B23M2.xs) certP02 F4B23M2.accepted
theorem unit19 : Done (tickets F4B23M0.block F4B23M0.xs) := done_all (b := F4B23M0.block) (xs := F4B23M0.xs) certP00 F4B23M0.accepted
theorem unit20 : Done (tickets F4B23M1.block F4B23M1.xs) := done_all (b := F4B23M1.block) (xs := F4B23M1.xs) certP01 F4B23M1.accepted
theorem unit21 : Done (tickets F4B24M2.block F4B24M2.xs) := done_all (b := F4B24M2.block) (xs := F4B24M2.xs) certP02 F4B24M2.accepted
theorem unit22 : Done (tickets F4B24M0.block F4B24M0.xs) := done_all (b := F4B24M0.block) (xs := F4B24M0.xs) certP00 F4B24M0.accepted
theorem unit23 : Done (tickets F4B24M1.block F4B24M1.xs) := done_all (b := F4B24M1.block) (xs := F4B24M1.xs) certP01 F4B24M1.accepted
theorem unit24 : Done (tickets F4B25M2.block F4B25M2.xs) := done_all (b := F4B25M2.block) (xs := F4B25M2.xs) certP02 F4B25M2.accepted
theorem unit25 : Done (tickets F4B25M0.block F4B25M0.xs) := done_all (b := F4B25M0.block) (xs := F4B25M0.xs) certP00 F4B25M0.accepted
theorem unit26 : Done (tickets F4B25M1.block F4B25M1.xs) := done_all (b := F4B25M1.block) (xs := F4B25M1.xs) certP01 F4B25M1.accepted
def members := ((((((tickets F4B17M2.block F4B17M2.xs) ++ (tickets F4B17M0.block F4B17M0.xs)) ++ ((tickets F4B17M1.block F4B17M1.xs) ++ (tickets F4B18M2.block F4B18M2.xs))) ++ (((tickets F4B18M0.block F4B18M0.xs) ++ (tickets F4B18M1.block F4B18M1.xs)) ++ ((tickets F4B19M2.block F4B19M2.xs) ++ (tickets F4B19M0.block F4B19M0.xs)))) ++ ((((tickets F4B19M1.block F4B19M1.xs) ++ (tickets F4B20M2.block F4B20M2.xs)) ++ ((tickets F4B20M0.block F4B20M0.xs) ++ (tickets F4B20M1.block F4B20M1.xs))) ++ (((tickets F4B21M2.block F4B21M2.xs) ++ (tickets F4B21M0.block F4B21M0.xs)) ++ ((tickets F4B21M1.block F4B21M1.xs) ++ (tickets F4B22M2.block F4B22M2.xs))))) ++ (((((tickets F4B22M0.block F4B22M0.xs) ++ (tickets F4B22M1.block F4B22M1.xs)) ++ ((tickets F4B23M2.block F4B23M2.xs) ++ (tickets F4B23M0.block F4B23M0.xs))) ++ (((tickets F4B23M1.block F4B23M1.xs) ++ (tickets F4B24M2.block F4B24M2.xs)) ++ ((tickets F4B24M0.block F4B24M0.xs) ++ (tickets F4B24M1.block F4B24M1.xs)))) ++ (((tickets F4B25M2.block F4B25M2.xs) ++ (tickets F4B25M0.block F4B25M0.xs)) ++ (tickets F4B25M1.block F4B25M1.xs))))
theorem verified : Done members := (together (together (together (together (together unit0 unit1) (together unit2 unit3)) (together (together unit4 unit5) (together unit6 unit7))) (together (together (together unit8 unit9) (together unit10 unit11)) (together (together unit12 unit13) (together unit14 unit15)))) (together (together (together (together unit16 unit17) (together unit18 unit19)) (together (together unit20 unit21) (together unit22 unit23))) (together (together unit24 unit25) unit26)))
theorem count : members.length = 20188 := by
  simp only [members,tickets,List.length_append,List.length_map,F4B17M2.count, F4B17M0.count, F4B17M1.count, F4B18M2.count, F4B18M0.count, F4B18M1.count, F4B19M2.count, F4B19M0.count, F4B19M1.count, F4B20M2.count, F4B20M0.count, F4B20M1.count, F4B21M2.count, F4B21M0.count, F4B21M1.count, F4B22M2.count, F4B22M0.count, F4B22M1.count, F4B23M2.count, F4B23M0.count, F4B23M1.count, F4B24M2.count, F4B24M0.count, F4B24M1.count, F4B25M2.count, F4B25M0.count, F4B25M1.count]
  <;> rfl
#print axioms verified
#print axioms count
end Thomson18.Whole.Factor.Permute.Vector.Seven
