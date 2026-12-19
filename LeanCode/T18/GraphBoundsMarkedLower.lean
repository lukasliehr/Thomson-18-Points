import T18.GraphBoundsMarkedBreak
import T18.GraphBoundsMarkedCuts

noncomputable section
namespace Thomson18.Marked.Special
open CAP CAP.Bernstein Crossing
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Wordlower14

noncomputable def wordAx : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (Swap.on (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAx : Frozen.num (paramsC 14 15 18) (Swap.on (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAx := by decide +kernel

noncomputable def wordAy : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (Swap.on (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAy : Frozen.num (paramsC 14 15 18) (Swap.on (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAy := by decide +kernel

noncomputable def wordAz : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (Swap.on (endpoint 14) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem okAz : Frozen.num (paramsC 14 15 18) (Swap.on (endpoint 14) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = wordAz := by decide +kernel

noncomputable def wordAd : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (Box12.Cache.correction (endpoint 14) panel14.patch panel14.patch panel14.patch))
theorem okAd : Frozen.num (paramsC 14 15 18) (Box12.Cache.correction (endpoint 14) panel14.patch panel14.patch panel14.patch) = wordAd := by decide +kernel

noncomputable def wordAr : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (extRe (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAr : Frozen.num (paramsC 14 15 18) (extRe (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAr := by decide +kernel

noncomputable def wordAs : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (extRe (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAs : Frozen.num (paramsC 14 15 18) (extRe (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAs := by decide +kernel

noncomputable def wordAi : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (extIm (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAi : Frozen.num (paramsC 14 15 18) (extIm (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAi := by decide +kernel

noncomputable def wordAj : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (extIm (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAj : Frozen.num (paramsC 14 15 18) (extIm (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAj := by decide +kernel

noncomputable def wordBx : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (Swap.on (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okBx : Frozen.num (paramsC 14 15 18) (Swap.on (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordBx := by decide +kernel

noncomputable def wordBy : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (Swap.on (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okBy : Frozen.num (paramsC 14 15 18) (Swap.on (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordBy := by decide +kernel

noncomputable def wordBz : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (Swap.on (endpoint 15) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem okBz : Frozen.num (paramsC 14 15 18) (Swap.on (endpoint 15) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = wordBz := by decide +kernel

noncomputable def wordBd : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (Box12.Cache.correction (endpoint 15) panel15.patch panel15.patch panel15.patch))
theorem okBd : Frozen.num (paramsC 14 15 18) (Box12.Cache.correction (endpoint 15) panel15.patch panel15.patch panel15.patch) = wordBd := by decide +kernel

noncomputable def wordBr : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (extRe (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okBr : Frozen.num (paramsC 14 15 18) (extRe (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordBr := by decide +kernel

noncomputable def wordBs : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (extRe (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okBs : Frozen.num (paramsC 14 15 18) (extRe (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordBs := by decide +kernel

noncomputable def wordBi : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (extIm (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okBi : Frozen.num (paramsC 14 15 18) (extIm (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordBi := by decide +kernel

noncomputable def wordBj : ℤ := closed_int% (Frozen.num (paramsC 14 15 18) (extIm (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okBj : Frozen.num (paramsC 14 15 18) (extIm (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordBj := by decide +kernel

end Wordlower14

theorem lower14 : checked 14 15 18 (smallRoot 14 15 panel14 panel15) lowerCut14 = true := by
  apply Frozen.sound (Swap.lo_eq 14 15 panel14 panel15)
  simp only [Frozen.test,Swap.lo,Swap.top,side,combine,Swap.fastLeft,Swap.outer,rhs,
    Frozen.num_add,Frozen.num_mul,Frozen.sub_num,Frozen.neg_num,
    Wordlower14.okAx,Wordlower14.okAy,Wordlower14.okAz,Wordlower14.okAd,
    Wordlower14.okAr,Wordlower14.okAs,Wordlower14.okAi,Wordlower14.okAj,
    Wordlower14.okBx,Wordlower14.okBy,Wordlower14.okBz,Wordlower14.okBd,
    Wordlower14.okBr,Wordlower14.okBs,Wordlower14.okBi,Wordlower14.okBj]
  decide +kernel
#print axioms lower14
end Thomson18.Marked.Special
