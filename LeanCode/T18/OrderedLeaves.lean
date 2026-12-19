import T18.Ordered
import T18.OrderedNode
import T18.OrderedLedger

/-! C11. Only the numerical exclusions on the 415,236 terminal chord
boxes are required here. All cuts, paths, moves and product-to-chord
conversions have already been accounted for. -/

namespace Thomson18.Ordered
noncomputable section
open CAP.Enum Replay

def LeafPrices : Prop := (∀ j ∈ jobsA, Priced j) ∧ (∀ j ∈ jobsB, Priced j)

theorem complete {js : List Job} {ss : List Stage} (hmatch : js.map source = requests ss)
    (ht : Checked js) (hs : allList valid ss = true) (hp : ∀ j ∈ js, Priced j) :
    ∀ a ∈ ss, StageDone a :=
  fun a ha c hc =>
    have hx : (a,c) ∈ js.map source := hmatch.symm ▸ request_mem ha hc
    let ⟨j, hj, he⟩ := List.mem_map.mp hx
    have ea : j.a = a := congrArg Prod.fst he
    have ec : j.c = c := congrArg Prod.snd he
    have hv : valid j.a = true := ea.symm ▸ (allList_iff _ _).mp hs a ha
    by simpa only [ea,ec] using exclusion hv (ht j hj) (hp j hj)

theorem exceptions_of_leafPrices (hp : LeafPrices) : Exceptions :=
  ⟨complete matchedA checkedA validA hp.1, complete matchedB checkedB validB hp.2⟩

#print axioms exceptions_of_leafPrices
#print axioms Replay.countA
#print axioms Replay.countB

end
end Thomson18.Ordered

