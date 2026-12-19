import T18.VectorFirst
import T18.VectorJobs.F4B26M2
import T18.VectorJobs.F4B26M0
import T18.VectorJobs.F4B26M1
import T18.VectorJobs.F4B27M2
import T18.VectorJobs.F4B27M0
import T18.VectorJobs.F4B27M1
import T18.VectorJobs.F4B28M2
import T18.VectorJobs.F4B28M0
import T18.VectorJobs.F4B28M1
import T18.VectorJobs.F4B29M2
import T18.VectorJobs.F4B29M0
import T18.VectorJobs.F4B29M1
import T18.VectorJobs.F4B30M2
import T18.VectorJobs.F4B30M0
import T18.VectorJobs.F4B30M1
import T18.VectorJobs.F4B31M2
import T18.VectorJobs.F4B31M0
import T18.VectorJobs.F4B31M1
import T18.VectorJobs.F4B32M2
import T18.VectorJobs.F4B32M0
import T18.VectorJobs.F4B32M1
import T18.VectorJobs.F4B33M2
import T18.VectorJobs.F4B33M0
import T18.VectorJobs.F4B33M1
import T18.VectorJobs.F4B34M2
import T18.VectorJobs.F4B34M0
import T18.VectorJobs.F4B34M1
import T18.VectorJobs.F4B35M2
import T18.VectorJobs.F4B35M0
import T18.VectorJobs.F4B35M1

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Eight
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
theorem unit0 : Done (tickets F4B26M2.block F4B26M2.xs) := done_all (b := F4B26M2.block) (xs := F4B26M2.xs) certP02 F4B26M2.accepted
theorem unit1 : Done (tickets F4B26M0.block F4B26M0.xs) := done_all (b := F4B26M0.block) (xs := F4B26M0.xs) certP00 F4B26M0.accepted
theorem unit2 : Done (tickets F4B26M1.block F4B26M1.xs) := done_all (b := F4B26M1.block) (xs := F4B26M1.xs) certP01 F4B26M1.accepted
theorem unit3 : Done (tickets F4B27M2.block F4B27M2.xs) := done_all (b := F4B27M2.block) (xs := F4B27M2.xs) certP02 F4B27M2.accepted
theorem unit4 : Done (tickets F4B27M0.block F4B27M0.xs) := done_all (b := F4B27M0.block) (xs := F4B27M0.xs) certP00 F4B27M0.accepted
theorem unit5 : Done (tickets F4B27M1.block F4B27M1.xs) := done_all (b := F4B27M1.block) (xs := F4B27M1.xs) certP01 F4B27M1.accepted
theorem unit6 : Done (tickets F4B28M2.block F4B28M2.xs) := done_all (b := F4B28M2.block) (xs := F4B28M2.xs) certP02 F4B28M2.accepted
theorem unit7 : Done (tickets F4B28M0.block F4B28M0.xs) := done_all (b := F4B28M0.block) (xs := F4B28M0.xs) certP00 F4B28M0.accepted
theorem unit8 : Done (tickets F4B28M1.block F4B28M1.xs) := done_all (b := F4B28M1.block) (xs := F4B28M1.xs) certP01 F4B28M1.accepted
theorem unit9 : Done (tickets F4B29M2.block F4B29M2.xs) := done_all (b := F4B29M2.block) (xs := F4B29M2.xs) certP02 F4B29M2.accepted
theorem unit10 : Done (tickets F4B29M0.block F4B29M0.xs) := done_all (b := F4B29M0.block) (xs := F4B29M0.xs) certP00 F4B29M0.accepted
theorem unit11 : Done (tickets F4B29M1.block F4B29M1.xs) := done_all (b := F4B29M1.block) (xs := F4B29M1.xs) certP01 F4B29M1.accepted
theorem unit12 : Done (tickets F4B30M2.block F4B30M2.xs) := done_all (b := F4B30M2.block) (xs := F4B30M2.xs) certP02 F4B30M2.accepted
theorem unit13 : Done (tickets F4B30M0.block F4B30M0.xs) := done_all (b := F4B30M0.block) (xs := F4B30M0.xs) certP00 F4B30M0.accepted
theorem unit14 : Done (tickets F4B30M1.block F4B30M1.xs) := done_all (b := F4B30M1.block) (xs := F4B30M1.xs) certP01 F4B30M1.accepted
theorem unit15 : Done (tickets F4B31M2.block F4B31M2.xs) := done_all (b := F4B31M2.block) (xs := F4B31M2.xs) certP02 F4B31M2.accepted
theorem unit16 : Done (tickets F4B31M0.block F4B31M0.xs) := done_all (b := F4B31M0.block) (xs := F4B31M0.xs) certP00 F4B31M0.accepted
theorem unit17 : Done (tickets F4B31M1.block F4B31M1.xs) := done_all (b := F4B31M1.block) (xs := F4B31M1.xs) certP01 F4B31M1.accepted
theorem unit18 : Done (tickets F4B32M2.block F4B32M2.xs) := done_all (b := F4B32M2.block) (xs := F4B32M2.xs) certP02 F4B32M2.accepted
theorem unit19 : Done (tickets F4B32M0.block F4B32M0.xs) := done_all (b := F4B32M0.block) (xs := F4B32M0.xs) certP00 F4B32M0.accepted
theorem unit20 : Done (tickets F4B32M1.block F4B32M1.xs) := done_all (b := F4B32M1.block) (xs := F4B32M1.xs) certP01 F4B32M1.accepted
theorem unit21 : Done (tickets F4B33M2.block F4B33M2.xs) := done_all (b := F4B33M2.block) (xs := F4B33M2.xs) certP02 F4B33M2.accepted
theorem unit22 : Done (tickets F4B33M0.block F4B33M0.xs) := done_all (b := F4B33M0.block) (xs := F4B33M0.xs) certP00 F4B33M0.accepted
theorem unit23 : Done (tickets F4B33M1.block F4B33M1.xs) := done_all (b := F4B33M1.block) (xs := F4B33M1.xs) certP01 F4B33M1.accepted
theorem unit24 : Done (tickets F4B34M2.block F4B34M2.xs) := done_all (b := F4B34M2.block) (xs := F4B34M2.xs) certP02 F4B34M2.accepted
theorem unit25 : Done (tickets F4B34M0.block F4B34M0.xs) := done_all (b := F4B34M0.block) (xs := F4B34M0.xs) certP00 F4B34M0.accepted
theorem unit26 : Done (tickets F4B34M1.block F4B34M1.xs) := done_all (b := F4B34M1.block) (xs := F4B34M1.xs) certP01 F4B34M1.accepted
theorem unit27 : Done (tickets F4B35M2.block F4B35M2.xs) := done_all (b := F4B35M2.block) (xs := F4B35M2.xs) certP02 F4B35M2.accepted
theorem unit28 : Done (tickets F4B35M0.block F4B35M0.xs) := done_all (b := F4B35M0.block) (xs := F4B35M0.xs) certP00 F4B35M0.accepted
theorem unit29 : Done (tickets F4B35M1.block F4B35M1.xs) := done_all (b := F4B35M1.block) (xs := F4B35M1.xs) certP01 F4B35M1.accepted
def members := ((((((tickets F4B26M2.block F4B26M2.xs) ++ (tickets F4B26M0.block F4B26M0.xs)) ++ ((tickets F4B26M1.block F4B26M1.xs) ++ (tickets F4B27M2.block F4B27M2.xs))) ++ (((tickets F4B27M0.block F4B27M0.xs) ++ (tickets F4B27M1.block F4B27M1.xs)) ++ ((tickets F4B28M2.block F4B28M2.xs) ++ (tickets F4B28M0.block F4B28M0.xs)))) ++ ((((tickets F4B28M1.block F4B28M1.xs) ++ (tickets F4B29M2.block F4B29M2.xs)) ++ ((tickets F4B29M0.block F4B29M0.xs) ++ (tickets F4B29M1.block F4B29M1.xs))) ++ (((tickets F4B30M2.block F4B30M2.xs) ++ (tickets F4B30M0.block F4B30M0.xs)) ++ ((tickets F4B30M1.block F4B30M1.xs) ++ (tickets F4B31M2.block F4B31M2.xs))))) ++ (((((tickets F4B31M0.block F4B31M0.xs) ++ (tickets F4B31M1.block F4B31M1.xs)) ++ ((tickets F4B32M2.block F4B32M2.xs) ++ (tickets F4B32M0.block F4B32M0.xs))) ++ (((tickets F4B32M1.block F4B32M1.xs) ++ (tickets F4B33M2.block F4B33M2.xs)) ++ ((tickets F4B33M0.block F4B33M0.xs) ++ (tickets F4B33M1.block F4B33M1.xs)))) ++ ((((tickets F4B34M2.block F4B34M2.xs) ++ (tickets F4B34M0.block F4B34M0.xs)) ++ ((tickets F4B34M1.block F4B34M1.xs) ++ (tickets F4B35M2.block F4B35M2.xs))) ++ ((tickets F4B35M0.block F4B35M0.xs) ++ (tickets F4B35M1.block F4B35M1.xs)))))
theorem verified : Done members := (together (together (together (together (together unit0 unit1) (together unit2 unit3)) (together (together unit4 unit5) (together unit6 unit7))) (together (together (together unit8 unit9) (together unit10 unit11)) (together (together unit12 unit13) (together unit14 unit15)))) (together (together (together (together unit16 unit17) (together unit18 unit19)) (together (together unit20 unit21) (together unit22 unit23))) (together (together (together unit24 unit25) (together unit26 unit27)) (together unit28 unit29))))
theorem count : members.length = 22261 := by
  simp only [members,tickets,List.length_append,List.length_map,F4B26M2.count, F4B26M0.count, F4B26M1.count, F4B27M2.count, F4B27M0.count, F4B27M1.count, F4B28M2.count, F4B28M0.count, F4B28M1.count, F4B29M2.count, F4B29M0.count, F4B29M1.count, F4B30M2.count, F4B30M0.count, F4B30M1.count, F4B31M2.count, F4B31M0.count, F4B31M1.count, F4B32M2.count, F4B32M0.count, F4B32M1.count, F4B33M2.count, F4B33M0.count, F4B33M1.count, F4B34M2.count, F4B34M0.count, F4B34M1.count, F4B35M2.count, F4B35M0.count, F4B35M1.count]
  <;> rfl
#print axioms verified
#print axioms count
end Thomson18.Whole.Factor.Permute.Vector.Eight
