import T18.GraphBoundsMarkedStamp12
import T18.GraphBoundsMarkedStamp13
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedSign12L

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem okN12HP : test 12 13 true 16 (both 12 13 P12.trial P13.trial true true) treeN12HP = true := by
  apply Weight.sound (Weight.full_eq 12 13 P12.trial P13.trial true true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx12,cachedy12,cachedz12,cachedr12,cacheds12,
    cachedi12,cachedj12,cachedx13,cachedy13,cachedz13,
    cachedr13,cacheds13,cachedi13,cachedj13,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN12HM : test 12 13 true 16 (both 12 13 P12.trial P13.trial true false) treeN12HM = true := by
  apply Weight.sound (Weight.full_eq 12 13 P12.trial P13.trial true false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx12,cachedy12,cachedz12,cachedr12,cacheds12,
    cachedi12,cachedj12,cachedx13,cachedy13,cachedz13,
    cachedr13,cacheds13,cachedi13,cachedj13,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem both12 : Both 12 13 := by
  apply checked_both P12.accepted P13.accepted leftShape12 rightShape12
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN12LM,okN12LM⟩
  · exact ⟨treeN12LP,okN12LP⟩
  · exact ⟨treeN12HM,okN12HM⟩
  · exact ⟨treeN12HP,okN12HP⟩
#print axioms both12

end Thomson18.Marked.Special.Exterior
