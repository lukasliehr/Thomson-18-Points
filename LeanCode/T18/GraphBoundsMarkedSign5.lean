import T18.GraphBoundsMarkedStamp5
import T18.GraphBoundsMarkedStamp6
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesA

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape5 : shape 5 6 P5.trial = true := by decide +kernel
theorem rightShape5 : shape 5 6 P6.trial = true := by decide +kernel

theorem okN5LZ : test 5 6 false 14 (poly 5 6 P5.trial P6.trial false) treeN5LZ = true := by
  apply Weight.sound (Weight.left_eq 5 6 P5.trial P6.trial false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,cachedx5,
    cachedy5,cachedz5,cachedr5,cacheds5,cachedx6,
    cachedy6,cachedz6,cachedr6,cacheds6]
  decide +kernel

theorem okN5HZ : test 5 6 true 14 (poly 5 6 P5.trial P6.trial true) treeN5HZ = true := by
  apply Weight.sound (Weight.left_eq 5 6 P5.trial P6.trial true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,cachedx5,
    cachedy5,cachedz5,cachedr5,cacheds5,cachedx6,
    cachedy6,cachedz6,cachedr6,cacheds6]
  decide +kernel

theorem zero5 : Zero 5 6 := by
  apply checked_zero P5.accepted P6.accepted leftShape5 rightShape5
  intro alt
  cases alt
  · exact ⟨treeN5LZ,okN5LZ⟩
  · exact ⟨treeN5HZ,okN5HZ⟩
#print axioms zero5

end Thomson18.Marked.Special.Exterior
