import T18.GraphBoundsMarkedStamp11
import T18.GraphBoundsMarkedStamp12
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedSign11L

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem okN11HP : test 11 12 true 16 (both 11 12 P11.trial P12.trial true true) treeN11HP = true := by
  apply Weight.sound (Weight.full_eq 11 12 P11.trial P12.trial true true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx11,cachedy11,cachedz11,cachedr11,cacheds11,
    cachedi11,cachedj11,cachedx12,cachedy12,cachedz12,
    cachedr12,cacheds12,cachedi12,cachedj12,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN11HM : test 11 12 true 16 (both 11 12 P11.trial P12.trial true false) treeN11HM = true := by
  apply Weight.sound (Weight.full_eq 11 12 P11.trial P12.trial true false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx11,cachedy11,cachedz11,cachedr11,cacheds11,
    cachedi11,cachedj11,cachedx12,cachedy12,cachedz12,
    cachedr12,cacheds12,cachedi12,cachedj12,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem both11 : Both 11 12 := by
  apply checked_both P11.accepted P12.accepted leftShape11 rightShape11
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN11LM,okN11LM⟩
  · exact ⟨treeN11LP,okN11LP⟩
  · exact ⟨treeN11HM,okN11HM⟩
  · exact ⟨treeN11HP,okN11HP⟩
#print axioms both11

end Thomson18.Marked.Special.Exterior
