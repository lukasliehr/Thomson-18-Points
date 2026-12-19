import T18.GraphBoundsMarkedUnary
import T18.GraphBoundsMarkedPair15
import T18.GraphBoundsMarkedBreak
import T18.GraphBoundsMarkedCuts

noncomputable section
namespace Thomson18.Marked.Special
open CAP CAP.Bernstein Crossing
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Wordupper16
theorem checkedA : Frozen.num (paramsC 16 17 14) (Swap.fastLeft (endpoint 16) panel16) = Wordupper15.wordB := Wordupper15.checkedB

noncomputable def wordB : ℤ := closed_int% (Frozen.num (paramsC 16 17 14) (Swap.fastLeft (endpoint 17) panel17))
theorem checkedB : Frozen.num (paramsC 16 17 14) (Swap.fastLeft (endpoint 17) panel17) = wordB := by decide +kernel

end Wordupper16

theorem upper16 : checked 16 17 14 (largeRoot 16 17 panel16 panel17) upperCut16 = true := by
  apply Frozen.sound (Swap.hi_eq 16 17 panel16 panel17)
  simp only [Frozen.test,Swap.hi,Swap.top,side,combine,Frozen.num_add,Frozen.num_mul,
    Wordupper16.checkedA,Wordupper16.checkedB]
  decide +kernel
#print axioms upper16

namespace Wordlower16
theorem okAx : Frozen.num (paramsC 16 17 18) (Swap.on (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower15.wordBx := Wordlower15.okBx
theorem okAy : Frozen.num (paramsC 16 17 18) (Swap.on (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower15.wordBy := Wordlower15.okBy
theorem okAz : Frozen.num (paramsC 16 17 18) (Swap.on (endpoint 16) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = Wordlower15.wordBz := Wordlower15.okBz
theorem okAd : Frozen.num (paramsC 16 17 18) (Box12.Cache.correction (endpoint 16) panel16.patch panel16.patch panel16.patch) = Wordlower15.wordBd := Wordlower15.okBd
theorem okAr : Frozen.num (paramsC 16 17 18) (extRe (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower15.wordBr := Wordlower15.okBr
theorem okAs : Frozen.num (paramsC 16 17 18) (extRe (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower15.wordBs := Wordlower15.okBs
theorem okAi : Frozen.num (paramsC 16 17 18) (extIm (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower15.wordBi := Wordlower15.okBi
theorem okAj : Frozen.num (paramsC 16 17 18) (extIm (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower15.wordBj := Wordlower15.okBj

noncomputable def wordBx : ℤ := closed_int% (Frozen.num (paramsC 16 17 18) (Swap.on (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okBx : Frozen.num (paramsC 16 17 18) (Swap.on (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordBx := by decide +kernel

noncomputable def wordBy : ℤ := closed_int% (Frozen.num (paramsC 16 17 18) (Swap.on (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okBy : Frozen.num (paramsC 16 17 18) (Swap.on (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordBy := by decide +kernel

noncomputable def wordBz : ℤ := closed_int% (Frozen.num (paramsC 16 17 18) (Swap.on (endpoint 17) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem okBz : Frozen.num (paramsC 16 17 18) (Swap.on (endpoint 17) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = wordBz := by decide +kernel

noncomputable def wordBd : ℤ := closed_int% (Frozen.num (paramsC 16 17 18) (Box12.Cache.correction (endpoint 17) panel17.patch panel17.patch panel17.patch))
theorem okBd : Frozen.num (paramsC 16 17 18) (Box12.Cache.correction (endpoint 17) panel17.patch panel17.patch panel17.patch) = wordBd := by decide +kernel

noncomputable def wordBr : ℤ := closed_int% (Frozen.num (paramsC 16 17 18) (extRe (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okBr : Frozen.num (paramsC 16 17 18) (extRe (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordBr := by decide +kernel

noncomputable def wordBs : ℤ := closed_int% (Frozen.num (paramsC 16 17 18) (extRe (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okBs : Frozen.num (paramsC 16 17 18) (extRe (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordBs := by decide +kernel

noncomputable def wordBi : ℤ := closed_int% (Frozen.num (paramsC 16 17 18) (extIm (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okBi : Frozen.num (paramsC 16 17 18) (extIm (endpoint 17) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordBi := by decide +kernel

noncomputable def wordBj : ℤ := closed_int% (Frozen.num (paramsC 16 17 18) (extIm (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okBj : Frozen.num (paramsC 16 17 18) (extIm (endpoint 17) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordBj := by decide +kernel

end Wordlower16

theorem lower16 : checked 16 17 18 (smallRoot 16 17 panel16 panel17) lowerCut16 = true := by
  apply Frozen.sound (Swap.lo_eq 16 17 panel16 panel17)
  simp only [Frozen.test,Swap.lo,Swap.top,side,combine,Swap.fastLeft,Swap.outer,rhs,
    Frozen.num_add,Frozen.num_mul,Frozen.sub_num,Frozen.neg_num,
    Wordlower16.okAx,Wordlower16.okAy,Wordlower16.okAz,Wordlower16.okAd,
    Wordlower16.okAr,Wordlower16.okAs,Wordlower16.okAi,Wordlower16.okAj,
    Wordlower16.okBx,Wordlower16.okBy,Wordlower16.okBz,Wordlower16.okBd,
    Wordlower16.okBr,Wordlower16.okBs,Wordlower16.okBi,Wordlower16.okBj]
  decide +kernel
#print axioms lower16

theorem common16 : Band 16 17 := proved valid16 valid17 lower16 upper16
#print axioms common16
end Thomson18.Marked.Special

/-! The remaining common intervals and the lateral checks. -/
namespace Thomson18.Marked.Special.Exterior
structure Common3 : Prop where
  lateral : Lateral
  low8 : checked 8 9 18 (smallRoot 8 9 panel8 panel9) lowerCut8 = true
  high8 : checked 8 9 14 (largeRoot 8 9 panel8 panel9) upperCut8 = true
  low9 : checked 9 10 18 (smallRoot 9 10 panel9 panel10) lowerCut9 = true
  high9 : checked 9 10 14 (largeRoot 9 10 panel9 panel10) upperCut9 = true
  low17 : checked 17 18 18 (smallRoot 17 18 panel17 panel18) lowerCut17 = true
  high17 : checked 17 18 14 (largeRoot 17 18 panel17 panel18) upperCut17 = true

theorem Common3.folded (h : Common3) : Cell.Folded :=
  TreesOnly.folded ⟨h.lateral,
    ⟨h.low8,h.high8,
     h.low9,h.high9,
     lower10,upper10,
     lower11,upper11,
     lower12,upper12,
     lower13,upper13,
     lower15,upper15,
     lower16,upper16,
     h.low17,h.high17,
     lower14⟩⟩
#print axioms Common3.folded
end Thomson18.Marked.Special.Exterior
