import T18.GraphBoundsMarkedStamp10
import T18.GraphBoundsMarkedStamp11
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedSign10L

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem okN10HP : test 10 11 true 16 (both 10 11 P10.trial P11.trial true true) treeN10HP = true := by
  apply Weight.sound (Weight.full_eq 10 11 P10.trial P11.trial true true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx10,cachedy10,cachedz10,cachedr10,cacheds10,
    cachedi10,cachedj10,cachedx11,cachedy11,cachedz11,
    cachedr11,cacheds11,cachedi11,cachedj11,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN10HM : test 10 11 true 16 (both 10 11 P10.trial P11.trial true false) treeN10HM = true := by
  apply Weight.sound (Weight.full_eq 10 11 P10.trial P11.trial true false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx10,cachedy10,cachedz10,cachedr10,cacheds10,
    cachedi10,cachedj10,cachedx11,cachedy11,cachedz11,
    cachedr11,cacheds11,cachedi11,cachedj11,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem both10 : Both 10 11 := by
  apply checked_both P10.accepted P11.accepted leftShape10 rightShape10
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN10LM,okN10LM⟩
  · exact ⟨treeN10LP,okN10LP⟩
  · exact ⟨treeN10HM,okN10HM⟩
  · exact ⟨treeN10HP,okN10HP⟩
#print axioms both10

end Thomson18.Marked.Special.Exterior
