import T18.VectorFirst
import T18.VectorJobs.F5B13M2
import T18.VectorJobs.F5B13M0
import T18.VectorJobs.F5B13M1
import T18.VectorJobs.F5B14M2
import T18.VectorJobs.F5B14M0
import T18.VectorJobs.F5B14M1
import T18.VectorJobs.F5B15M2
import T18.VectorJobs.F5B15M0
import T18.VectorJobs.F5B15M1
import T18.VectorJobs.F5B16M2
import T18.VectorJobs.F5B16M0
import T18.VectorJobs.F5B16M1
import T18.VectorJobs.F5B17M2
import T18.VectorJobs.F5B17M0
import T18.VectorJobs.F5B17M1
import T18.VectorJobs.F5B18M2
import T18.VectorJobs.F5B18M0
import T18.VectorJobs.F5B18M1
import T18.VectorJobs.F5B19M2
import T18.VectorJobs.F5B19M0
import T18.VectorJobs.F5B19M1
import T18.VectorJobs.F5B20M2
import T18.VectorJobs.F5B20M0
import T18.VectorJobs.F5B20M1

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Ten
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
theorem unit0 : Done (tickets F5B13M2.block F5B13M2.xs) := done_all (b := F5B13M2.block) (xs := F5B13M2.xs) certP02 F5B13M2.accepted
theorem unit1 : Done (tickets F5B13M0.block F5B13M0.xs) := done_all (b := F5B13M0.block) (xs := F5B13M0.xs) certP00 F5B13M0.accepted
theorem unit2 : Done (tickets F5B13M1.block F5B13M1.xs) := done_all (b := F5B13M1.block) (xs := F5B13M1.xs) certP01 F5B13M1.accepted
theorem unit3 : Done (tickets F5B14M2.block F5B14M2.xs) := done_all (b := F5B14M2.block) (xs := F5B14M2.xs) certP02 F5B14M2.accepted
theorem unit4 : Done (tickets F5B14M0.block F5B14M0.xs) := done_all (b := F5B14M0.block) (xs := F5B14M0.xs) certP00 F5B14M0.accepted
theorem unit5 : Done (tickets F5B14M1.block F5B14M1.xs) := done_all (b := F5B14M1.block) (xs := F5B14M1.xs) certP01 F5B14M1.accepted
theorem unit6 : Done (tickets F5B15M2.block F5B15M2.xs) := done_all (b := F5B15M2.block) (xs := F5B15M2.xs) certP02 F5B15M2.accepted
theorem unit7 : Done (tickets F5B15M0.block F5B15M0.xs) := done_all (b := F5B15M0.block) (xs := F5B15M0.xs) certP00 F5B15M0.accepted
theorem unit8 : Done (tickets F5B15M1.block F5B15M1.xs) := done_all (b := F5B15M1.block) (xs := F5B15M1.xs) certP01 F5B15M1.accepted
theorem unit9 : Done (tickets F5B16M2.block F5B16M2.xs) := done_all (b := F5B16M2.block) (xs := F5B16M2.xs) certP02 F5B16M2.accepted
theorem unit10 : Done (tickets F5B16M0.block F5B16M0.xs) := done_all (b := F5B16M0.block) (xs := F5B16M0.xs) certP00 F5B16M0.accepted
theorem unit11 : Done (tickets F5B16M1.block F5B16M1.xs) := done_all (b := F5B16M1.block) (xs := F5B16M1.xs) certP01 F5B16M1.accepted
theorem unit12 : Done (tickets F5B17M2.block F5B17M2.xs) := done_all (b := F5B17M2.block) (xs := F5B17M2.xs) certP02 F5B17M2.accepted
theorem unit13 : Done (tickets F5B17M0.block F5B17M0.xs) := done_all (b := F5B17M0.block) (xs := F5B17M0.xs) certP00 F5B17M0.accepted
theorem unit14 : Done (tickets F5B17M1.block F5B17M1.xs) := done_all (b := F5B17M1.block) (xs := F5B17M1.xs) certP01 F5B17M1.accepted
theorem unit15 : Done (tickets F5B18M2.block F5B18M2.xs) := done_all (b := F5B18M2.block) (xs := F5B18M2.xs) certP02 F5B18M2.accepted
theorem unit16 : Done (tickets F5B18M0.block F5B18M0.xs) := done_all (b := F5B18M0.block) (xs := F5B18M0.xs) certP00 F5B18M0.accepted
theorem unit17 : Done (tickets F5B18M1.block F5B18M1.xs) := done_all (b := F5B18M1.block) (xs := F5B18M1.xs) certP01 F5B18M1.accepted
theorem unit18 : Done (tickets F5B19M2.block F5B19M2.xs) := done_all (b := F5B19M2.block) (xs := F5B19M2.xs) certP02 F5B19M2.accepted
theorem unit19 : Done (tickets F5B19M0.block F5B19M0.xs) := done_all (b := F5B19M0.block) (xs := F5B19M0.xs) certP00 F5B19M0.accepted
theorem unit20 : Done (tickets F5B19M1.block F5B19M1.xs) := done_all (b := F5B19M1.block) (xs := F5B19M1.xs) certP01 F5B19M1.accepted
theorem unit21 : Done (tickets F5B20M2.block F5B20M2.xs) := done_all (b := F5B20M2.block) (xs := F5B20M2.xs) certP02 F5B20M2.accepted
theorem unit22 : Done (tickets F5B20M0.block F5B20M0.xs) := done_all (b := F5B20M0.block) (xs := F5B20M0.xs) certP00 F5B20M0.accepted
theorem unit23 : Done (tickets F5B20M1.block F5B20M1.xs) := done_all (b := F5B20M1.block) (xs := F5B20M1.xs) certP01 F5B20M1.accepted
def members := ((((((tickets F5B13M2.block F5B13M2.xs) ++ (tickets F5B13M0.block F5B13M0.xs)) ++ ((tickets F5B13M1.block F5B13M1.xs) ++ (tickets F5B14M2.block F5B14M2.xs))) ++ (((tickets F5B14M0.block F5B14M0.xs) ++ (tickets F5B14M1.block F5B14M1.xs)) ++ ((tickets F5B15M2.block F5B15M2.xs) ++ (tickets F5B15M0.block F5B15M0.xs)))) ++ ((((tickets F5B15M1.block F5B15M1.xs) ++ (tickets F5B16M2.block F5B16M2.xs)) ++ ((tickets F5B16M0.block F5B16M0.xs) ++ (tickets F5B16M1.block F5B16M1.xs))) ++ (((tickets F5B17M2.block F5B17M2.xs) ++ (tickets F5B17M0.block F5B17M0.xs)) ++ ((tickets F5B17M1.block F5B17M1.xs) ++ (tickets F5B18M2.block F5B18M2.xs))))) ++ ((((tickets F5B18M0.block F5B18M0.xs) ++ (tickets F5B18M1.block F5B18M1.xs)) ++ ((tickets F5B19M2.block F5B19M2.xs) ++ (tickets F5B19M0.block F5B19M0.xs))) ++ (((tickets F5B19M1.block F5B19M1.xs) ++ (tickets F5B20M2.block F5B20M2.xs)) ++ ((tickets F5B20M0.block F5B20M0.xs) ++ (tickets F5B20M1.block F5B20M1.xs)))))
theorem verified : Done members := (together (together (together (together (together unit0 unit1) (together unit2 unit3)) (together (together unit4 unit5) (together unit6 unit7))) (together (together (together unit8 unit9) (together unit10 unit11)) (together (together unit12 unit13) (together unit14 unit15)))) (together (together (together unit16 unit17) (together unit18 unit19)) (together (together unit20 unit21) (together unit22 unit23))))
theorem count : members.length = 17613 := by
  simp only [members,tickets,List.length_append,List.length_map,F5B13M2.count, F5B13M0.count, F5B13M1.count, F5B14M2.count, F5B14M0.count, F5B14M1.count, F5B15M2.count, F5B15M0.count, F5B15M1.count, F5B16M2.count, F5B16M0.count, F5B16M1.count, F5B17M2.count, F5B17M0.count, F5B17M1.count, F5B18M2.count, F5B18M0.count, F5B18M1.count, F5B19M2.count, F5B19M0.count, F5B19M1.count, F5B20M2.count, F5B20M0.count, F5B20M1.count]
  <;> rfl
#print axioms verified
#print axioms count
end Thomson18.Whole.Factor.Permute.Vector.Ten
