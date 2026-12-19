import T18.GraphBoundsMarkedStamp14
import T18.GraphBoundsMarkedStamp15
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedSign14L

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem okN14HP : test 14 15 true 16 (both 14 15 P14.trial P15.trial true true) treeN14HP = true := by
  apply Weight.sound (Weight.full_eq 14 15 P14.trial P15.trial true true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx14,cachedy14,cachedz14,cachedr14,cacheds14,
    cachedi14,cachedj14,cachedx15,cachedy15,cachedz15,
    cachedr15,cacheds15,cachedi15,cachedj15,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN14HM : test 14 15 true 16 (both 14 15 P14.trial P15.trial true false) treeN14HM = true := by
  apply Weight.sound (Weight.full_eq 14 15 P14.trial P15.trial true false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx14,cachedy14,cachedz14,cachedr14,cacheds14,
    cachedi14,cachedj14,cachedx15,cachedy15,cachedz15,
    cachedr15,cacheds15,cachedi15,cachedj15,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem both14 : Both 14 15 := by
  apply checked_both P14.accepted P15.accepted leftShape14 rightShape14
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN14LM,okN14LM⟩
  · exact ⟨treeN14LP,okN14LP⟩
  · exact ⟨treeN14HM,okN14HM⟩
  · exact ⟨treeN14HP,okN14HP⟩
#print axioms both14

end Thomson18.Marked.Special.Exterior
