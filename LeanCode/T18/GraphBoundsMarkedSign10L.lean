import T18.GraphBoundsMarkedStamp10
import T18.GraphBoundsMarkedStamp11
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesD

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape10 : shape 10 11 P10.trial = true := by decide +kernel
theorem rightShape10 : shape 10 11 P11.trial = true := by decide +kernel

theorem okN10LP : test 10 11 false 16 (both 10 11 P10.trial P11.trial false true) treeN10LP = true := by
  apply Weight.sound (Weight.full_eq 10 11 P10.trial P11.trial false true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx10,cachedy10,cachedz10,cachedr10,cacheds10,
    cachedi10,cachedj10,cachedx11,cachedy11,cachedz11,
    cachedr11,cacheds11,cachedi11,cachedj11,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN10LM : test 10 11 false 16 (both 10 11 P10.trial P11.trial false false) treeN10LM = true := by
  apply Weight.sound (Weight.full_eq 10 11 P10.trial P11.trial false false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx10,cachedy10,cachedz10,cachedr10,cacheds10,
    cachedi10,cachedj10,cachedx11,cachedy11,cachedz11,
    cachedr11,cacheds11,cachedi11,cachedj11,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

end Thomson18.Marked.Special.Exterior
