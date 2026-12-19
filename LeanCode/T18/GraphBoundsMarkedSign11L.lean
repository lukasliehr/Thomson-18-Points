import T18.GraphBoundsMarkedStamp11
import T18.GraphBoundsMarkedStamp12
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesD
import T18.GraphBoundsMarkedAxesE

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape11 : shape 11 12 P11.trial = true := by decide +kernel
theorem rightShape11 : shape 11 12 P12.trial = true := by decide +kernel

theorem okN11LP : test 11 12 false 16 (both 11 12 P11.trial P12.trial false true) treeN11LP = true := by
  apply Weight.sound (Weight.full_eq 11 12 P11.trial P12.trial false true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx11,cachedy11,cachedz11,cachedr11,cacheds11,
    cachedi11,cachedj11,cachedx12,cachedy12,cachedz12,
    cachedr12,cacheds12,cachedi12,cachedj12,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

theorem okN11LM : test 11 12 false 16 (both 11 12 P11.trial P12.trial false false) treeN11LM = true := by
  apply Weight.sound (Weight.full_eq 11 12 P11.trial P12.trial false false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,Weight.imCore,
    cachedx11,cachedy11,cachedz11,cachedr11,cacheds11,
    cachedi11,cachedj11,cachedx12,cachedy12,cachedz12,
    cachedr12,cacheds12,cachedi12,cachedj12,
    Weight.full,Weight.imSide,Weight.num_signed]
  decide +kernel

end Thomson18.Marked.Special.Exterior
