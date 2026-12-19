import T18.GraphBoundsMarkedStamp16
import T18.GraphBoundsMarkedStamp17
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedSign16L

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem okN16HP : test 16 17 true 16 (both 16 17 P16.trial P17.trial true true) treeN16HP = true := by
  apply Weight.sound (Weight.full_eq 16 17 P16.trial P17.trial true true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx16,cachedy16,cachedz16,cachedr16,cacheds16,
    cachedi16,cachedj16,cachedx17,cachedy17,cachedz17,
    cachedr17,cacheds17,cachedi17,cachedj17,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN16HM : test 16 17 true 16 (both 16 17 P16.trial P17.trial true false) treeN16HM = true := by
  apply Weight.sound (Weight.full_eq 16 17 P16.trial P17.trial true false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx16,cachedy16,cachedz16,cachedr16,cacheds16,
    cachedi16,cachedj16,cachedx17,cachedy17,cachedz17,
    cachedr17,cacheds17,cachedi17,cachedj17,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem both16 : Both 16 17 := by
  apply checked_both P16.accepted P17.accepted leftShape16 rightShape16
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN16LM,okN16LM⟩
  · exact ⟨treeN16LP,okN16LP⟩
  · exact ⟨treeN16HM,okN16HM⟩
  · exact ⟨treeN16HP,okN16HP⟩
#print axioms both16

end Thomson18.Marked.Special.Exterior
