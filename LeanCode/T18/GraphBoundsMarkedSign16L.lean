import T18.GraphBoundsMarkedStamp16
import T18.GraphBoundsMarkedStamp17
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesF

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape16 : shape 16 17 P16.trial = true := by decide +kernel
theorem rightShape16 : shape 16 17 P17.trial = true := by decide +kernel

theorem okN16LP : test 16 17 false 16 (both 16 17 P16.trial P17.trial false true) treeN16LP = true := by
  apply Weight.sound (Weight.full_eq 16 17 P16.trial P17.trial false true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx16,cachedy16,cachedz16,cachedr16,cacheds16,
    cachedi16,cachedj16,cachedx17,cachedy17,cachedz17,
    cachedr17,cacheds17,cachedi17,cachedj17,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN16LM : test 16 17 false 16 (both 16 17 P16.trial P17.trial false false) treeN16LM = true := by
  apply Weight.sound (Weight.full_eq 16 17 P16.trial P17.trial false false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx16,cachedy16,cachedz16,cachedr16,cacheds16,
    cachedi16,cachedj16,cachedx17,cachedy17,cachedz17,
    cachedr17,cacheds17,cachedi17,cachedj17,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

end Thomson18.Marked.Special.Exterior
