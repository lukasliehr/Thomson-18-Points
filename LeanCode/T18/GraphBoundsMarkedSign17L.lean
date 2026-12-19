import T18.GraphBoundsMarkedStamp17
import T18.GraphBoundsMarkedStamp18
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesF

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape17 : shape 17 18 P17.trial = true := by decide +kernel
theorem rightShape17 : shape 17 18 P18.trial = true := by decide +kernel

theorem okN17LP : test 17 18 false 16 (both 17 18 P17.trial P18.trial false true) treeN17LP = true := by
  apply Weight.sound (Weight.full_eq 17 18 P17.trial P18.trial false true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx17,cachedy17,cachedz17,cachedr17,cacheds17,
    cachedi17,cachedj17,cachedx18,cachedy18,cachedz18,
    cachedr18,cacheds18,cachedi18,cachedj18,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN17LM : test 17 18 false 16 (both 17 18 P17.trial P18.trial false false) treeN17LM = true := by
  apply Weight.sound (Weight.full_eq 17 18 P17.trial P18.trial false false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx17,cachedy17,cachedz17,cachedr17,cacheds17,
    cachedi17,cachedj17,cachedx18,cachedy18,cachedz18,
    cachedr18,cacheds18,cachedi18,cachedj18,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

end Thomson18.Marked.Special.Exterior
