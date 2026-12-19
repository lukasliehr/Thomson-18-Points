import T18.GraphBoundsMarkedStamp6
import T18.GraphBoundsMarkedStamp7
import T18.GraphBoundsMarkedTrees
import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedAxesA

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing

set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

theorem leftShape6 : shape 6 7 P6.trial = true := by decide +kernel
theorem rightShape6 : shape 6 7 P7.trial = true := by decide +kernel

theorem okN6LZ : test 6 7 false 14 (poly 6 7 P6.trial P7.trial false) treeN6LZ = true := by
  apply Weight.sound (Weight.left_eq 6 7 P6.trial P7.trial false)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,cachedx6,
    cachedy6,cachedz6,cachedr6,cacheds6,cachedx7,
    cachedy7,cachedz7,cachedr7,cacheds7]
  decide +kernel

theorem okN6HZ : test 6 7 true 14 (poly 6 7 P6.trial P7.trial true) treeN6HZ = true := by
  apply Weight.sound (Weight.left_eq 6 7 P6.trial P7.trial true)
  simp only [Weight.pointTest,Weight.left,combine,Weight.realSide,
    Frozen.num_add,Frozen.num_mul,Weight.realCore,Swap.outer,Weight.num_sub,Weight.num_neg,cachedx6,
    cachedy6,cachedz6,cachedr6,cacheds6,cachedx7,
    cachedy7,cachedz7,cachedr7,cacheds7]
  decide +kernel

theorem zero6 : Zero 6 7 := by
  apply checked_zero P6.accepted P7.accepted leftShape6 rightShape6
  intro alt
  cases alt
  · exact ⟨treeN6LZ,okN6LZ⟩
  · exact ⟨treeN6HZ,okN6HZ⟩
#print axioms zero6

end Thomson18.Marked.Special.Exterior
