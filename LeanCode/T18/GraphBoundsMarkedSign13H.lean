import T18.GraphBoundsMarkedStamp13
import T18.GraphBoundsMarkedStamp14
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedSign13L

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem okN13HP : test 13 14 true 16 (both 13 14 P13.trial P14.trial true true) treeN13HP = true := by
  apply Weight.sound (Weight.full_eq 13 14 P13.trial P14.trial true true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx13,cachedy13,cachedz13,cachedr13,cacheds13,
    cachedi13,cachedj13,cachedx14,cachedy14,cachedz14,
    cachedr14,cacheds14,cachedi14,cachedj14,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN13HM : test 13 14 true 16 (both 13 14 P13.trial P14.trial true false) treeN13HM = true := by
  apply Weight.sound (Weight.full_eq 13 14 P13.trial P14.trial true false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx13,cachedy13,cachedz13,cachedr13,cacheds13,
    cachedi13,cachedj13,cachedx14,cachedy14,cachedz14,
    cachedr14,cacheds14,cachedi14,cachedj14,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem both13 : Both 13 14 := by
  apply checked_both P13.accepted P14.accepted leftShape13 rightShape13
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN13LM,okN13LM⟩
  · exact ⟨treeN13LP,okN13LP⟩
  · exact ⟨treeN13HM,okN13HM⟩
  · exact ⟨treeN13HP,okN13HP⟩
#print axioms both13

end Thomson18.Marked.Special.Exterior
