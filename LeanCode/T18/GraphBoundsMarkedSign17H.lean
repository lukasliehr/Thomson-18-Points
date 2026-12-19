import T18.GraphBoundsMarkedStamp17
import T18.GraphBoundsMarkedStamp18
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedSign17L

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem okN17HP : test 17 18 true 16 (both 17 18 P17.trial P18.trial true true) treeN17HP = true := by
  apply Weight.sound (Weight.full_eq 17 18 P17.trial P18.trial true true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx17,cachedy17,cachedz17,cachedr17,cacheds17,
    cachedi17,cachedj17,cachedx18,cachedy18,cachedz18,
    cachedr18,cacheds18,cachedi18,cachedj18,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN17HM : test 17 18 true 16 (both 17 18 P17.trial P18.trial true false) treeN17HM = true := by
  apply Weight.sound (Weight.full_eq 17 18 P17.trial P18.trial true false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx17,cachedy17,cachedz17,cachedr17,cacheds17,
    cachedi17,cachedj17,cachedx18,cachedy18,cachedz18,
    cachedr18,cacheds18,cachedi18,cachedj18,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem both17 : Both 17 18 := by
  apply checked_both P17.accepted P18.accepted leftShape17 rightShape17
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN17LM,okN17LM⟩
  · exact ⟨treeN17LP,okN17LP⟩
  · exact ⟨treeN17HM,okN17HM⟩
  · exact ⟨treeN17HP,okN17HP⟩
#print axioms both17

end Thomson18.Marked.Special.Exterior
