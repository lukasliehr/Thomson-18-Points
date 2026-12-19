import T18.GraphBoundsMarkedStamp2
import T18.GraphBoundsMarkedStamp3
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesB
import T18.GraphBoundsMarkedAxesC

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape2 : shape 2 3 P2.trial = true := by decide +kernel
theorem rightShape2 : shape 2 3 P3.trial = true := by decide +kernel

theorem okN2LZ : test 2 3 false 14 (poly 2 3 P2.trial P3.trial false) treeN2LZ = true := by
  apply Weight.sound (Weight.left_eq 2 3 P2.trial P3.trial false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,cachedx2,
    cachedy2,cachedz2,cachedr2,cacheds2,cachedx3,
    cachedy3,cachedz3,cachedr3,cacheds3]
  decide +kernel

theorem okN2HZ : test 2 3 true 14 (poly 2 3 P2.trial P3.trial true) treeN2HZ = true := by
  apply Weight.sound (Weight.left_eq 2 3 P2.trial P3.trial true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,cachedx2,
    cachedy2,cachedz2,cachedr2,cacheds2,cachedx3,
    cachedy3,cachedz3,cachedr3,cacheds3]
  decide +kernel

theorem zero2 : Zero 2 3 := by
  apply checked_zero P2.accepted P3.accepted leftShape2 rightShape2
  intro alt
  cases alt
  · exact ⟨treeN2LZ,okN2LZ⟩
  · exact ⟨treeN2HZ,okN2HZ⟩
#print axioms zero2

end Thomson18.Marked.Special.Exterior
