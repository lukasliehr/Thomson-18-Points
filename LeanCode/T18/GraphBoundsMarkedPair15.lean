import T18.GraphBoundsMarkedPair10
import T18.GraphBoundsMarkedUnary
import T18.GraphBoundsMarkedBand
import T18.GraphBoundsMarkedBreak
import T18.GraphBoundsMarkedCuts

noncomputable section
namespace Thomson18.Marked.Special
open CAP CAP.Bernstein Crossing
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Wordupper15
theorem checkedA : Frozen.num (paramsC 15 16 14) (Swap.fastLeft (endpoint 15) panel15) = Wordupper14.wordB := Wordupper14.checkedB

noncomputable def wordB : ℤ := closed_int% (Frozen.num (paramsC 15 16 14) (Swap.fastLeft (endpoint 16) panel16))
theorem checkedB : Frozen.num (paramsC 15 16 14) (Swap.fastLeft (endpoint 16) panel16) = wordB := by decide +kernel

end Wordupper15

theorem upper15 : checked 15 16 14 (largeRoot 15 16 panel15 panel16) upperCut15 = true := by
  apply Frozen.sound (Swap.hi_eq 15 16 panel15 panel16)
  simp only [Frozen.test,Swap.hi,Swap.top,side,combine,Frozen.num_add,Frozen.num_mul,
    Wordupper15.checkedA,Wordupper15.checkedB]
  decide +kernel
#print axioms upper15

namespace Wordlower15
theorem okAx : Frozen.num (paramsC 15 16 18) (Swap.on (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower14.wordBx := Wordlower14.okBx
theorem okAy : Frozen.num (paramsC 15 16 18) (Swap.on (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower14.wordBy := Wordlower14.okBy
theorem okAz : Frozen.num (paramsC 15 16 18) (Swap.on (endpoint 15) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = Wordlower14.wordBz := Wordlower14.okBz
theorem okAd : Frozen.num (paramsC 15 16 18) (Box12.Cache.correction (endpoint 15) panel15.patch panel15.patch panel15.patch) = Wordlower14.wordBd := Wordlower14.okBd
theorem okAr : Frozen.num (paramsC 15 16 18) (extRe (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower14.wordBr := Wordlower14.okBr
theorem okAs : Frozen.num (paramsC 15 16 18) (extRe (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower14.wordBs := Wordlower14.okBs
theorem okAi : Frozen.num (paramsC 15 16 18) (extIm (endpoint 15) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower14.wordBi := Wordlower14.okBi
theorem okAj : Frozen.num (paramsC 15 16 18) (extIm (endpoint 15) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower14.wordBj := Wordlower14.okBj

noncomputable def wordBx : ℤ := closed_int% (Frozen.num (paramsC 15 16 18) (Swap.on (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okBx : Frozen.num (paramsC 15 16 18) (Swap.on (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordBx := by decide +kernel

noncomputable def wordBy : ℤ := closed_int% (Frozen.num (paramsC 15 16 18) (Swap.on (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okBy : Frozen.num (paramsC 15 16 18) (Swap.on (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordBy := by decide +kernel

noncomputable def wordBz : ℤ := closed_int% (Frozen.num (paramsC 15 16 18) (Swap.on (endpoint 16) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem okBz : Frozen.num (paramsC 15 16 18) (Swap.on (endpoint 16) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = wordBz := by decide +kernel

noncomputable def wordBd : ℤ := closed_int% (Frozen.num (paramsC 15 16 18) (Box12.Cache.correction (endpoint 16) panel16.patch panel16.patch panel16.patch))
theorem okBd : Frozen.num (paramsC 15 16 18) (Box12.Cache.correction (endpoint 16) panel16.patch panel16.patch panel16.patch) = wordBd := by decide +kernel

noncomputable def wordBr : ℤ := closed_int% (Frozen.num (paramsC 15 16 18) (extRe (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okBr : Frozen.num (paramsC 15 16 18) (extRe (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordBr := by decide +kernel

noncomputable def wordBs : ℤ := closed_int% (Frozen.num (paramsC 15 16 18) (extRe (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okBs : Frozen.num (paramsC 15 16 18) (extRe (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordBs := by decide +kernel

noncomputable def wordBi : ℤ := closed_int% (Frozen.num (paramsC 15 16 18) (extIm (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okBi : Frozen.num (paramsC 15 16 18) (extIm (endpoint 16) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordBi := by decide +kernel

noncomputable def wordBj : ℤ := closed_int% (Frozen.num (paramsC 15 16 18) (extIm (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okBj : Frozen.num (paramsC 15 16 18) (extIm (endpoint 16) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordBj := by decide +kernel

end Wordlower15

theorem lower15 : checked 15 16 18 (smallRoot 15 16 panel15 panel16) lowerCut15 = true := by
  apply Frozen.sound (Swap.lo_eq 15 16 panel15 panel16)
  simp only [Frozen.test,Swap.lo,Swap.top,side,combine,Swap.fastLeft,Swap.outer,rhs,
    Frozen.num_add,Frozen.num_mul,Frozen.sub_num,Frozen.neg_num,
    Wordlower15.okAx,Wordlower15.okAy,Wordlower15.okAz,Wordlower15.okAd,
    Wordlower15.okAr,Wordlower15.okAs,Wordlower15.okAi,Wordlower15.okAj,
    Wordlower15.okBx,Wordlower15.okBy,Wordlower15.okBz,Wordlower15.okBd,
    Wordlower15.okBr,Wordlower15.okBs,Wordlower15.okBi,Wordlower15.okBj]
  decide +kernel
#print axioms lower15

theorem common15 : Band 15 16 := proved valid15 valid16 lower15 upper15
#print axioms common15
end Thomson18.Marked.Special

/-! The remaining common intervals and the lateral checks. -/
namespace Thomson18.Marked.Special.Exterior
structure Common4 : Prop where
  lateral : Lateral
  low8 : checked 8 9 18 (smallRoot 8 9 panel8 panel9) lowerCut8 = true
  high8 : checked 8 9 14 (largeRoot 8 9 panel8 panel9) upperCut8 = true
  low9 : checked 9 10 18 (smallRoot 9 10 panel9 panel10) lowerCut9 = true
  high9 : checked 9 10 14 (largeRoot 9 10 panel9 panel10) upperCut9 = true
  low16 : checked 16 17 18 (smallRoot 16 17 panel16 panel17) lowerCut16 = true
  high16 : checked 16 17 14 (largeRoot 16 17 panel16 panel17) upperCut16 = true
  low17 : checked 17 18 18 (smallRoot 17 18 panel17 panel18) lowerCut17 = true
  high17 : checked 17 18 14 (largeRoot 17 18 panel17 panel18) upperCut17 = true

theorem Common4.folded (h : Common4) : Cell.Folded :=
  TreesOnly.folded ⟨h.lateral,
    ⟨h.low8,h.high8,
     h.low9,h.high9,
     lower10,upper10,
     lower11,upper11,
     lower12,upper12,
     lower13,upper13,
     lower15,upper15,
     h.low16,h.high16,
     h.low17,h.high17,
     lower14⟩⟩
#print axioms Common4.folded
end Thomson18.Marked.Special.Exterior
