import T18.GraphBoundsMarkedStamp8
import T18.GraphBoundsMarkedStamp9
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesD

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape8 : shape 8 9 P8.trial = true := by decide +kernel
theorem rightShape8 : shape 8 9 P9.trial = true := by decide +kernel

theorem okN8LP : test 8 9 false 16 (both 8 9 P8.trial P9.trial false true) treeN8LP = true := by
  apply Weight.sound (Weight.full_eq 8 9 P8.trial P9.trial false true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx8,cachedy8,cachedz8,cachedr8,cacheds8,
    cachedi8,cachedj8,cachedx9,cachedy9,cachedz9,
    cachedr9,cacheds9,cachedi9,cachedj9,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN8LM : test 8 9 false 16 (both 8 9 P8.trial P9.trial false false) treeN8LM = true := by
  apply Weight.sound (Weight.full_eq 8 9 P8.trial P9.trial false false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx8,cachedy8,cachedz8,cachedr8,cacheds8,
    cachedi8,cachedj8,cachedx9,cachedy9,cachedz9,
    cachedr9,cacheds9,cachedi9,cachedj9,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

end Thomson18.Marked.Special.Exterior
