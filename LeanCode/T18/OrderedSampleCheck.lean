import T18.OrderedSampleData
import T18.OrderedSampleProof

/-! The original signed factors for two complete numerical exclusions
in the second ordered record. The eight-segment checker only uses
integer arithmetic. No numerical hypotheses are assumed. -/
namespace Thomson18.Ordered.Samples
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

theorem price3 : sample3.priceCheck regions = true := by decide +kernel
theorem price9 : sample9.priceCheck regions = true := by decide +kernel
theorem bounds3 : sample3.boxCheck regions = true := by decide +kernel
theorem bounds9 : sample9.boxCheck regions = true := by decide +kernel

theorem excluded3 : Excluded stageB0 cut3 :=
  Sample.excluded (x := sample3) regions_checked price3 bounds3
theorem excluded9 : Excluded stageB0 cut9 :=
  Sample.excluded (x := sample9) regions_checked price9 bounds9

theorem actual : cut3 ∈ stageB0.rows ∧ cut9 ∈ stageB0.rows ∧ stageB0 ∈ stagesB :=
  ⟨List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
     List.mem_cons_of_mem _ List.mem_cons_self,
   List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
     List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
     List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
     List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
     List.mem_cons_of_mem _ List.mem_cons_self,
   List.mem_cons_self⟩

#print axioms excluded3
#print axioms excluded9
end
end Thomson18.Ordered.Samples

