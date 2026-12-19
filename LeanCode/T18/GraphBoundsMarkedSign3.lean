import T18.GraphBoundsMarkedStamp3
import T18.GraphBoundsMarkedStamp4
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesC

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape3 : shape 3 4 P3.trial = true := by decide +kernel
theorem rightShape3 : shape 3 4 P4.trial = true := by decide +kernel

theorem okN3LZ : test 3 4 false 14 (poly 3 4 P3.trial P4.trial false) treeN3LZ = true := by
  apply Weight.sound (Weight.left_eq 3 4 P3.trial P4.trial false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,cachedx3,
    cachedy3,cachedz3,cachedr3,cacheds3,cachedx4,
    cachedy4,cachedz4,cachedr4,cacheds4]
  decide +kernel

theorem okN3HZ : test 3 4 true 14 (poly 3 4 P3.trial P4.trial true) treeN3HZ = true := by
  apply Weight.sound (Weight.left_eq 3 4 P3.trial P4.trial true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,cachedx3,
    cachedy3,cachedz3,cachedr3,cacheds3,cachedx4,
    cachedy4,cachedz4,cachedr4,cacheds4]
  decide +kernel

theorem zero3 : Zero 3 4 := by
  apply checked_zero P3.accepted P4.accepted leftShape3 rightShape3
  intro alt
  cases alt
  · exact ⟨treeN3LZ,okN3LZ⟩
  · exact ⟨treeN3HZ,okN3HZ⟩
#print axioms zero3

end Thomson18.Marked.Special.Exterior
