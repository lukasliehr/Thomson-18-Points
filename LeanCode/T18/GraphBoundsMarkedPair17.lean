import T18.GraphBoundsMarkedUnary
import T18.GraphBoundsMarkedPair16
import T18.GraphBoundsMarkedBreak
import T18.GraphBoundsMarkedCuts

noncomputable section
namespace Thomson18.Marked.Special
open CAP CAP.Bernstein Crossing
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Wordupper17
theorem checkedA : Frozen.num (paramsC 17 18 14) (Swap.fastLeft (endpoint 17) panel17) = Wordupper16.wordB := Wordupper16.checkedB

noncomputable def wordB : ℤ := closed_int% (Frozen.num (paramsC 17 18 14) (Swap.fastLeft (endpoint 18) panel18))
theorem checkedB : Frozen.num (paramsC 17 18 14) (Swap.fastLeft (endpoint 18) panel18) = wordB := by decide +kernel

end Wordupper17

theorem upper17 : checked 17 18 14 (largeRoot 17 18 panel17 panel18) upperCut17 = true := by
  apply Frozen.sound (Swap.hi_eq 17 18 panel17 panel18)
  simp only [Frozen.test,Swap.hi,Swap.top,side,combine,Frozen.num_add,Frozen.num_mul,
    Wordupper17.checkedA,Wordupper17.checkedB]
  decide +kernel
#print axioms upper17

namespace Wordlower17
theorem okAx : Frozen.num (paramsC 17 18 18) (Swap.on (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower16.wordBx := Wordlower16.okBx
theorem okAy : Frozen.num (paramsC 17 18 18) (Swap.on (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower16.wordBy := Wordlower16.okBy
theorem okAz : Frozen.num (paramsC 17 18 18) (Swap.on (endpoint 17) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = Wordlower16.wordBz := Wordlower16.okBz
theorem okAd : Frozen.num (paramsC 17 18 18) (Box12.Cache.correction (endpoint 17) panel17.patch panel17.patch panel17.patch) = Wordlower16.wordBd := Wordlower16.okBd
theorem okAr : Frozen.num (paramsC 17 18 18) (extRe (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower16.wordBr := Wordlower16.okBr
theorem okAs : Frozen.num (paramsC 17 18 18) (extRe (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower16.wordBs := Wordlower16.okBs
theorem okAi : Frozen.num (paramsC 17 18 18) (extIm (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower16.wordBi := Wordlower16.okBi
theorem okAj : Frozen.num (paramsC 17 18 18) (extIm (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower16.wordBj := Wordlower16.okBj

noncomputable def wordBx : ℤ := closed_int% (Frozen.num (paramsC 17 18 18) (Swap.on (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okBx : Frozen.num (paramsC 17 18 18) (Swap.on (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordBx := by decide +kernel

noncomputable def wordBy : ℤ := closed_int% (Frozen.num (paramsC 17 18 18) (Swap.on (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okBy : Frozen.num (paramsC 17 18 18) (Swap.on (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordBy := by decide +kernel

noncomputable def wordBz : ℤ := closed_int% (Frozen.num (paramsC 17 18 18) (Swap.on (endpoint 18) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem okBz : Frozen.num (paramsC 17 18 18) (Swap.on (endpoint 18) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = wordBz := by decide +kernel

noncomputable def wordBd : ℤ := closed_int% (Frozen.num (paramsC 17 18 18) (Box12.Cache.correction (endpoint 18) panel18.patch panel18.patch panel18.patch))
theorem okBd : Frozen.num (paramsC 17 18 18) (Box12.Cache.correction (endpoint 18) panel18.patch panel18.patch panel18.patch) = wordBd := by decide +kernel

noncomputable def wordBr : ℤ := closed_int% (Frozen.num (paramsC 17 18 18) (extRe (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okBr : Frozen.num (paramsC 17 18 18) (extRe (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordBr := by decide +kernel

noncomputable def wordBs : ℤ := closed_int% (Frozen.num (paramsC 17 18 18) (extRe (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okBs : Frozen.num (paramsC 17 18 18) (extRe (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordBs := by decide +kernel

noncomputable def wordBi : ℤ := closed_int% (Frozen.num (paramsC 17 18 18) (extIm (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okBi : Frozen.num (paramsC 17 18 18) (extIm (endpoint 18) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordBi := by decide +kernel

noncomputable def wordBj : ℤ := closed_int% (Frozen.num (paramsC 17 18 18) (extIm (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okBj : Frozen.num (paramsC 17 18 18) (extIm (endpoint 18) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordBj := by decide +kernel

end Wordlower17

theorem lower17 : checked 17 18 18 (smallRoot 17 18 panel17 panel18) lowerCut17 = true := by
  apply Frozen.sound (Swap.lo_eq 17 18 panel17 panel18)
  simp only [Frozen.test,Swap.lo,Swap.top,side,combine,Swap.fastLeft,Swap.outer,rhs,
    Frozen.num_add,Frozen.num_mul,Frozen.sub_num,Frozen.neg_num,
    Wordlower17.okAx,Wordlower17.okAy,Wordlower17.okAz,Wordlower17.okAd,
    Wordlower17.okAr,Wordlower17.okAs,Wordlower17.okAi,Wordlower17.okAj,
    Wordlower17.okBx,Wordlower17.okBy,Wordlower17.okBz,Wordlower17.okBd,
    Wordlower17.okBr,Wordlower17.okBs,Wordlower17.okBi,Wordlower17.okBj]
  decide +kernel
#print axioms lower17

theorem common17 : Band 17 18 := proved valid17 valid18 lower17 upper17
#print axioms common17
end Thomson18.Marked.Special

/-! The remaining common intervals and the lateral checks. -/
namespace Thomson18.Marked.Special.Exterior
structure Common2 : Prop where
  lateral : Lateral
  low8 : checked 8 9 18 (smallRoot 8 9 panel8 panel9) lowerCut8 = true
  high8 : checked 8 9 14 (largeRoot 8 9 panel8 panel9) upperCut8 = true
  low9 : checked 9 10 18 (smallRoot 9 10 panel9 panel10) lowerCut9 = true
  high9 : checked 9 10 14 (largeRoot 9 10 panel9 panel10) upperCut9 = true

theorem Common2.folded (h : Common2) : Cell.Folded :=
  TreesOnly.folded ⟨h.lateral,
    ⟨h.low8,h.high8,
     h.low9,h.high9,
     lower10,upper10,
     lower11,upper11,
     lower12,upper12,
     lower13,upper13,
     lower15,upper15,
     lower16,upper16,
     lower17,upper17,
     lower14⟩⟩
#print axioms Common2.folded
end Thomson18.Marked.Special.Exterior
