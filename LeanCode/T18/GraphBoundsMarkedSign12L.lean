import T18.GraphBoundsMarkedStamp12
import T18.GraphBoundsMarkedStamp13
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesE

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape12 : shape 12 13 P12.trial = true := by decide +kernel
theorem rightShape12 : shape 12 13 P13.trial = true := by decide +kernel

theorem okN12LP : test 12 13 false 16 (both 12 13 P12.trial P13.trial false true) treeN12LP = true := by
  apply Weight.sound (Weight.full_eq 12 13 P12.trial P13.trial false true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx12,cachedy12,cachedz12,cachedr12,cacheds12,
    cachedi12,cachedj12,cachedx13,cachedy13,cachedz13,
    cachedr13,cacheds13,cachedi13,cachedj13,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN12LM : test 12 13 false 16 (both 12 13 P12.trial P13.trial false false) treeN12LM = true := by
  apply Weight.sound (Weight.full_eq 12 13 P12.trial P13.trial false false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx12,cachedy12,cachedz12,cachedr12,cacheds12,
    cachedi12,cachedj12,cachedx13,cachedy13,cachedz13,
    cachedr13,cacheds13,cachedi13,cachedj13,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

end Thomson18.Marked.Special.Exterior
