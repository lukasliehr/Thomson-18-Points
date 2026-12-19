import T18.GraphBoundsMarkedStamp1
import T18.GraphBoundsMarkedStamp2
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesB

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape1 : shape 1 2 P1.trial = true := by decide +kernel
theorem rightShape1 : shape 1 2 P2.trial = true := by decide +kernel

theorem okN1LZ : test 1 2 false 14 (poly 1 2 P1.trial P2.trial false) treeN1LZ = true := by
  apply Weight.sound (Weight.left_eq 1 2 P1.trial P2.trial false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,cachedx1,
    cachedy1,cachedz1,cachedr1,cacheds1,cachedx2,
    cachedy2,cachedz2,cachedr2,cacheds2]
  decide +kernel

theorem okN1HZ : test 1 2 true 14 (poly 1 2 P1.trial P2.trial true) treeN1HZ = true := by
  apply Weight.sound (Weight.left_eq 1 2 P1.trial P2.trial true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,cachedx1,
    cachedy1,cachedz1,cachedr1,cacheds1,cachedx2,
    cachedy2,cachedz2,cachedr2,cacheds2]
  decide +kernel

theorem zero1 : Zero 1 2 := by
  apply checked_zero P1.accepted P2.accepted leftShape1 rightShape1
  intro alt
  cases alt
  · exact ⟨treeN1LZ,okN1LZ⟩
  · exact ⟨treeN1HZ,okN1HZ⟩
#print axioms zero1

end Thomson18.Marked.Special.Exterior
