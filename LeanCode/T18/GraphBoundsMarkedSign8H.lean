import T18.GraphBoundsMarkedStamp8
import T18.GraphBoundsMarkedStamp9
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedSign8L

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem okN8HP : test 8 9 true 16 (both 8 9 P8.trial P9.trial true true) treeN8HP = true := by
  apply Weight.sound (Weight.full_eq 8 9 P8.trial P9.trial true true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx8,cachedy8,cachedz8,cachedr8,cacheds8,
    cachedi8,cachedj8,cachedx9,cachedy9,cachedz9,
    cachedr9,cacheds9,cachedi9,cachedj9,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN8HM : test 8 9 true 16 (both 8 9 P8.trial P9.trial true false) treeN8HM = true := by
  apply Weight.sound (Weight.full_eq 8 9 P8.trial P9.trial true false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx8,cachedy8,cachedz8,cachedr8,cacheds8,
    cachedi8,cachedj8,cachedx9,cachedy9,cachedz9,
    cachedr9,cacheds9,cachedi9,cachedj9,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem both8 : Both 8 9 := by
  apply checked_both P8.accepted P9.accepted leftShape8 rightShape8
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN8LM,okN8LM⟩
  · exact ⟨treeN8LP,okN8LP⟩
  · exact ⟨treeN8HM,okN8HM⟩
  · exact ⟨treeN8HP,okN8HP⟩
#print axioms both8

end Thomson18.Marked.Special.Exterior
