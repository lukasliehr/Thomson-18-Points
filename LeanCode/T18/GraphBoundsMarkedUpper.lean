import T18.GraphBoundsMarkedFrozen
import T18.GraphBoundsMarkedCuts

noncomputable section
namespace Thomson18.Marked.Special
open CAP CAP.Bernstein Crossing
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Wordupper14

noncomputable def wordA : ℤ := closed_int% (Frozen.num (paramsC 14 15 14) (Swap.fastLeft (endpoint 14) panel14))
theorem checkedA : Frozen.num (paramsC 14 15 14) (Swap.fastLeft (endpoint 14) panel14) = wordA := by decide +kernel

noncomputable def wordB : ℤ := closed_int% (Frozen.num (paramsC 14 15 14) (Swap.fastLeft (endpoint 15) panel15))
theorem checkedB : Frozen.num (paramsC 14 15 14) (Swap.fastLeft (endpoint 15) panel15) = wordB := by decide +kernel

end Wordupper14

theorem upper14 : checked 14 15 14 (largeRoot 14 15 panel14 panel15) upperCut14 = true := by
  apply Frozen.sound (Swap.hi_eq 14 15 panel14 panel15)
  simp only [Frozen.test,Swap.hi,Swap.top,side,combine,Frozen.num_add,Frozen.num_mul,
    Wordupper14.checkedA,Wordupper14.checkedB]
  decide +kernel
#print axioms upper14
end Thomson18.Marked.Special
