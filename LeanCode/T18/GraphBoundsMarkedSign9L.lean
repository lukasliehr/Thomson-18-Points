import T18.GraphBoundsMarkedStamp9
import T18.GraphBoundsMarkedStamp10
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesD

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape9 : shape 9 10 P9.trial = true := by decide +kernel
theorem rightShape9 : shape 9 10 P10.trial = true := by decide +kernel

theorem okN9LP : test 9 10 false 16 (both 9 10 P9.trial P10.trial false true) treeN9LP = true := by
  apply Weight.sound (Weight.full_eq 9 10 P9.trial P10.trial false true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx9,cachedy9,cachedz9,cachedr9,cacheds9,
    cachedi9,cachedj9,cachedx10,cachedy10,cachedz10,
    cachedr10,cacheds10,cachedi10,cachedj10,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN9LM : test 9 10 false 16 (both 9 10 P9.trial P10.trial false false) treeN9LM = true := by
  apply Weight.sound (Weight.full_eq 9 10 P9.trial P10.trial false false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx9,cachedy9,cachedz9,cachedr9,cacheds9,
    cachedi9,cachedj9,cachedx10,cachedy10,cachedz10,
    cachedr10,cacheds10,cachedi10,cachedj10,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

end Thomson18.Marked.Special.Exterior
