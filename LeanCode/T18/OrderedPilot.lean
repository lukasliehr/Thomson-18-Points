import T18.OrderedFinite
import T18.OrderedSampleCheck

/-! Remove the two directly proved exclusions from the remaining
degree-six numerical premise. -/
namespace Thomson18.Ordered
noncomputable section
open CAP.Enum Replay Samples
open scoped Classical

def IsProved (j : Job) : Prop :=
  j.a = stageB0 ∧ (j.c = cut3 ∨ j.c = cut9)

def Remaining : Prop := (∀ j ∈ jobsA, Numbers j) ∧
  (∀ j ∈ jobsB, ¬IsProved j → Numbers j)

theorem covered_pilot {j : Job} (h : IsProved j) : Excluded j.a j.c :=
  h.2.elim
    (fun he => by rw [h.1,he]; exact excluded3)
    (fun he => by rw [h.1,he]; exact excluded9)

theorem exclusions_B (h : Remaining) {j : Job} (hj : j ∈ jobsB)
    (hv : valid j.a = true) : Excluded j.a j.c :=
  if hp : IsProved j then covered_pilot hp else
    exclusion hv (checkedB _ hj) (numbers_priced (h.2 _ hj hp))

theorem complete_B (h : Remaining) : ∀ a ∈ stagesB, StageDone a :=
  fun a ha c hc =>
    have hx : (a,c) ∈ jobsB.map source := matchedB.symm ▸ request_mem ha hc
    let ⟨j, hj, he⟩ := List.mem_map.mp hx
    have ea : j.a = a := congrArg Prod.fst he
    have ec : j.c = c := congrArg Prod.snd he
    have hv : valid j.a = true := ea.symm ▸ (allList_iff _ _).mp validB a ha
    by simpa only [ea,ec] using exclusions_B h hj hv

theorem exceptions_of_remaining (h : Remaining) : Exceptions :=
  ⟨complete matchedA checkedA validA (fun _ hj => numbers_priced (h.1 _ hj)), complete_B h⟩

#print axioms exceptions_of_remaining
end
end Thomson18.Ordered

