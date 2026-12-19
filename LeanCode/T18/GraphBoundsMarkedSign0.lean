import T18.GraphBoundsMarkedStamp0
import T18.GraphBoundsMarkedStamp1
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesB

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape0 : shape 0 1 P0.trial = true := by decide +kernel
theorem rightShape0 : shape 0 1 P1.trial = true := by decide +kernel

theorem okN0LZ : test 0 1 false 14 (poly 0 1 P0.trial P1.trial false) treeN0LZ = true := by
  apply Weight.sound (Weight.left_eq 0 1 P0.trial P1.trial false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,cachedx0,
    cachedy0,cachedz0,cachedr0,cacheds0,cachedx1,
    cachedy1,cachedz1,cachedr1,cacheds1]
  decide +kernel

theorem okN0HZ : test 0 1 true 14 (poly 0 1 P0.trial P1.trial true) treeN0HZ = true := by
  apply Weight.sound (Weight.left_eq 0 1 P0.trial P1.trial true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,cachedx0,
    cachedy0,cachedz0,cachedr0,cacheds0,cachedx1,
    cachedy1,cachedz1,cachedr1,cacheds1]
  decide +kernel

theorem zero0 : Zero 0 1 := by
  apply checked_zero P0.accepted P1.accepted leftShape0 rightShape0
  intro alt
  cases alt
  · exact ⟨treeN0LZ,okN0LZ⟩
  · exact ⟨treeN0HZ,okN0HZ⟩
#print axioms zero0

end Thomson18.Marked.Special.Exterior
