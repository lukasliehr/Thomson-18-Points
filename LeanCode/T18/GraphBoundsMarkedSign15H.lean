import T18.GraphBoundsMarkedStamp15
import T18.GraphBoundsMarkedStamp16
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedSign15L

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem okN15HP : test 15 16 true 16 (both 15 16 P15.trial P16.trial true true) treeN15HP = true := by
  apply Weight.sound (Weight.full_eq 15 16 P15.trial P16.trial true true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx15,cachedy15,cachedz15,cachedr15,cacheds15,
    cachedi15,cachedj15,cachedx16,cachedy16,cachedz16,
    cachedr16,cacheds16,cachedi16,cachedj16,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN15HM : test 15 16 true 16 (both 15 16 P15.trial P16.trial true false) treeN15HM = true := by
  apply Weight.sound (Weight.full_eq 15 16 P15.trial P16.trial true false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx15,cachedy15,cachedz15,cachedr15,cacheds15,
    cachedi15,cachedj15,cachedx16,cachedy16,cachedz16,
    cachedr16,cacheds16,cachedi16,cachedj16,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem both15 : Both 15 16 := by
  apply checked_both P15.accepted P16.accepted leftShape15 rightShape15
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN15LM,okN15LM⟩
  · exact ⟨treeN15LP,okN15LP⟩
  · exact ⟨treeN15HM,okN15HM⟩
  · exact ⟨treeN15HP,okN15HP⟩
#print axioms both15

end Thomson18.Marked.Special.Exterior
