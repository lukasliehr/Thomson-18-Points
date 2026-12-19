import T18.GraphBoundsMarkedStamp15
import T18.GraphBoundsMarkedStamp16
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesE
import T18.GraphBoundsMarkedAxesF

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape15 : shape 15 16 P15.trial = true := by decide +kernel
theorem rightShape15 : shape 15 16 P16.trial = true := by decide +kernel

theorem okN15LP : test 15 16 false 16 (both 15 16 P15.trial P16.trial false true) treeN15LP = true := by
  apply Weight.sound (Weight.full_eq 15 16 P15.trial P16.trial false true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx15,cachedy15,cachedz15,cachedr15,cacheds15,
    cachedi15,cachedj15,cachedx16,cachedy16,cachedz16,
    cachedr16,cacheds16,cachedi16,cachedj16,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN15LM : test 15 16 false 16 (both 15 16 P15.trial P16.trial false false) treeN15LM = true := by
  apply Weight.sound (Weight.full_eq 15 16 P15.trial P16.trial false false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx15,cachedy15,cachedz15,cachedr15,cacheds15,
    cachedi15,cachedj15,cachedx16,cachedy16,cachedz16,
    cachedr16,cacheds16,cachedi16,cachedj16,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

end Thomson18.Marked.Special.Exterior
