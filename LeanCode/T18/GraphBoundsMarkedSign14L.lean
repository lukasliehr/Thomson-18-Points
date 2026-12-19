import T18.GraphBoundsMarkedStamp14
import T18.GraphBoundsMarkedStamp15
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesE

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape14 : shape 14 15 P14.trial = true := by decide +kernel
theorem rightShape14 : shape 14 15 P15.trial = true := by decide +kernel

theorem okN14LP : test 14 15 false 16 (both 14 15 P14.trial P15.trial false true) treeN14LP = true := by
  apply Weight.sound (Weight.full_eq 14 15 P14.trial P15.trial false true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx14,cachedy14,cachedz14,cachedr14,cacheds14,
    cachedi14,cachedj14,cachedx15,cachedy15,cachedz15,
    cachedr15,cacheds15,cachedi15,cachedj15,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN14LM : test 14 15 false 16 (both 14 15 P14.trial P15.trial false false) treeN14LM = true := by
  apply Weight.sound (Weight.full_eq 14 15 P14.trial P15.trial false false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx14,cachedy14,cachedz14,cachedr14,cacheds14,
    cachedi14,cachedj14,cachedx15,cachedy15,cachedz15,
    cachedr15,cacheds15,cachedi15,cachedj15,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

end Thomson18.Marked.Special.Exterior
