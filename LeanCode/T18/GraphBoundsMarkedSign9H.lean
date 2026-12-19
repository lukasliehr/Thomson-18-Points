import T18.GraphBoundsMarkedStamp9
import T18.GraphBoundsMarkedStamp10
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedSign9L

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem okN9HP : test 9 10 true 16 (both 9 10 P9.trial P10.trial true true) treeN9HP = true := by
  apply Weight.sound (Weight.full_eq 9 10 P9.trial P10.trial true true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx9,cachedy9,cachedz9,cachedr9,cacheds9,
    cachedi9,cachedj9,cachedx10,cachedy10,cachedz10,
    cachedr10,cacheds10,cachedi10,cachedj10,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN9HM : test 9 10 true 16 (both 9 10 P9.trial P10.trial true false) treeN9HM = true := by
  apply Weight.sound (Weight.full_eq 9 10 P9.trial P10.trial true false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx9,cachedy9,cachedz9,cachedr9,cacheds9,
    cachedi9,cachedj9,cachedx10,cachedy10,cachedz10,
    cachedr10,cacheds10,cachedi10,cachedj10,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem both9 : Both 9 10 := by
  apply checked_both P9.accepted P10.accepted leftShape9 rightShape9
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN9LM,okN9LM⟩
  · exact ⟨treeN9LP,okN9LP⟩
  · exact ⟨treeN9HM,okN9HM⟩
  · exact ⟨treeN9HP,okN9HP⟩
#print axioms both9

end Thomson18.Marked.Special.Exterior
