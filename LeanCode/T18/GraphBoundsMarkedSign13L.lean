import T18.GraphBoundsMarkedStamp13
import T18.GraphBoundsMarkedStamp14
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesE

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape13 : shape 13 14 P13.trial = true := by decide +kernel
theorem rightShape13 : shape 13 14 P14.trial = true := by decide +kernel

theorem okN13LP : test 13 14 false 16 (both 13 14 P13.trial P14.trial false true) treeN13LP = true := by
  apply Weight.sound (Weight.full_eq 13 14 P13.trial P14.trial false true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx13,cachedy13,cachedz13,cachedr13,cacheds13,
    cachedi13,cachedj13,cachedx14,cachedy14,cachedz14,
    cachedr14,cacheds14,cachedi14,cachedj14,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN13LM : test 13 14 false 16 (both 13 14 P13.trial P14.trial false false) treeN13LM = true := by
  apply Weight.sound (Weight.full_eq 13 14 P13.trial P14.trial false false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx13,cachedy13,cachedz13,cachedr13,cacheds13,
    cachedi13,cachedj13,cachedx14,cachedy14,cachedz14,
    cachedr14,cacheds14,cachedi14,cachedj14,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

end Thomson18.Marked.Special.Exterior
