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

namespace Wordupper13

noncomputable def wordA : ℤ := closed_int% (Frozen.num (paramsC 13 14 14) (Swap.fastLeft (endpoint 13) panel13))
theorem checkedA : Frozen.num (paramsC 13 14 14) (Swap.fastLeft (endpoint 13) panel13) = wordA := by decide +kernel
theorem checkedB : Frozen.num (paramsC 13 14 14) (Swap.fastLeft (endpoint 14) panel14) = Wordupper14.wordA := Wordupper14.checkedA

end Wordupper13

theorem upper13 : checked 13 14 14 (largeRoot 13 14 panel13 panel14) upperCut13 = true := by
  apply Frozen.sound (Swap.hi_eq 13 14 panel13 panel14)
  simp only [Frozen.test,Swap.hi,Swap.top,side,combine,Frozen.num_add,Frozen.num_mul,
    Wordupper13.checkedA,Wordupper13.checkedB]
  decide +kernel
#print axioms upper13

namespace Wordlower13

noncomputable def wordAx : ℤ := closed_int% (Frozen.num (paramsC 13 14 18) (Swap.on (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAx : Frozen.num (paramsC 13 14 18) (Swap.on (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAx := by decide +kernel

noncomputable def wordAy : ℤ := closed_int% (Frozen.num (paramsC 13 14 18) (Swap.on (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAy : Frozen.num (paramsC 13 14 18) (Swap.on (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAy := by decide +kernel

noncomputable def wordAz : ℤ := closed_int% (Frozen.num (paramsC 13 14 18) (Swap.on (endpoint 13) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem okAz : Frozen.num (paramsC 13 14 18) (Swap.on (endpoint 13) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = wordAz := by decide +kernel

noncomputable def wordAd : ℤ := closed_int% (Frozen.num (paramsC 13 14 18) (Box12.Cache.correction (endpoint 13) panel13.patch panel13.patch panel13.patch))
theorem okAd : Frozen.num (paramsC 13 14 18) (Box12.Cache.correction (endpoint 13) panel13.patch panel13.patch panel13.patch) = wordAd := by decide +kernel

noncomputable def wordAr : ℤ := closed_int% (Frozen.num (paramsC 13 14 18) (extRe (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAr : Frozen.num (paramsC 13 14 18) (extRe (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAr := by decide +kernel

noncomputable def wordAs : ℤ := closed_int% (Frozen.num (paramsC 13 14 18) (extRe (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAs : Frozen.num (paramsC 13 14 18) (extRe (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAs := by decide +kernel

noncomputable def wordAi : ℤ := closed_int% (Frozen.num (paramsC 13 14 18) (extIm (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAi : Frozen.num (paramsC 13 14 18) (extIm (endpoint 13) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAi := by decide +kernel

noncomputable def wordAj : ℤ := closed_int% (Frozen.num (paramsC 13 14 18) (extIm (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAj : Frozen.num (paramsC 13 14 18) (extIm (endpoint 13) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAj := by decide +kernel
theorem okBx : Frozen.num (paramsC 13 14 18) (Swap.on (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower14.wordAx := Wordlower14.okAx
theorem okBy : Frozen.num (paramsC 13 14 18) (Swap.on (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower14.wordAy := Wordlower14.okAy
theorem okBz : Frozen.num (paramsC 13 14 18) (Swap.on (endpoint 14) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = Wordlower14.wordAz := Wordlower14.okAz
theorem okBd : Frozen.num (paramsC 13 14 18) (Box12.Cache.correction (endpoint 14) panel14.patch panel14.patch panel14.patch) = Wordlower14.wordAd := Wordlower14.okAd
theorem okBr : Frozen.num (paramsC 13 14 18) (extRe (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower14.wordAr := Wordlower14.okAr
theorem okBs : Frozen.num (paramsC 13 14 18) (extRe (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower14.wordAs := Wordlower14.okAs
theorem okBi : Frozen.num (paramsC 13 14 18) (extIm (endpoint 14) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower14.wordAi := Wordlower14.okAi
theorem okBj : Frozen.num (paramsC 13 14 18) (extIm (endpoint 14) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower14.wordAj := Wordlower14.okAj

end Wordlower13

theorem lower13 : checked 13 14 18 (smallRoot 13 14 panel13 panel14) lowerCut13 = true := by
  apply Frozen.sound (Swap.lo_eq 13 14 panel13 panel14)
  simp only [Frozen.test,Swap.lo,Swap.top,side,combine,Swap.fastLeft,Swap.outer,rhs,
    Frozen.num_add,Frozen.num_mul,Frozen.sub_num,Frozen.neg_num,
    Wordlower13.okAx,Wordlower13.okAy,Wordlower13.okAz,Wordlower13.okAd,
    Wordlower13.okAr,Wordlower13.okAs,Wordlower13.okAi,Wordlower13.okAj,
    Wordlower13.okBx,Wordlower13.okBy,Wordlower13.okBz,Wordlower13.okBd,
    Wordlower13.okBr,Wordlower13.okBs,Wordlower13.okBi,Wordlower13.okBj]
  decide +kernel
#print axioms lower13

theorem common13 : Band 13 14 := proved valid13 valid14 lower13 upper13
#print axioms common13
end Thomson18.Marked.Special

/-! The remaining common intervals and the lateral checks. -/
namespace Thomson18.Marked.Special.Exterior
structure Common8 : Prop where
  lateral : Lateral
  low8 : checked 8 9 18 (smallRoot 8 9 panel8 panel9) lowerCut8 = true
  high8 : checked 8 9 14 (largeRoot 8 9 panel8 panel9) upperCut8 = true
  low9 : checked 9 10 18 (smallRoot 9 10 panel9 panel10) lowerCut9 = true
  high9 : checked 9 10 14 (largeRoot 9 10 panel9 panel10) upperCut9 = true
  low10 : checked 10 11 18 (smallRoot 10 11 panel10 panel11) lowerCut10 = true
  high10 : checked 10 11 14 (largeRoot 10 11 panel10 panel11) upperCut10 = true
  low11 : checked 11 12 18 (smallRoot 11 12 panel11 panel12) lowerCut11 = true
  high11 : checked 11 12 14 (largeRoot 11 12 panel11 panel12) upperCut11 = true
  low12 : checked 12 13 18 (smallRoot 12 13 panel12 panel13) lowerCut12 = true
  high12 : checked 12 13 14 (largeRoot 12 13 panel12 panel13) upperCut12 = true
  low15 : checked 15 16 18 (smallRoot 15 16 panel15 panel16) lowerCut15 = true
  high15 : checked 15 16 14 (largeRoot 15 16 panel15 panel16) upperCut15 = true
  low16 : checked 16 17 18 (smallRoot 16 17 panel16 panel17) lowerCut16 = true
  high16 : checked 16 17 14 (largeRoot 16 17 panel16 panel17) upperCut16 = true
  low17 : checked 17 18 18 (smallRoot 17 18 panel17 panel18) lowerCut17 = true
  high17 : checked 17 18 14 (largeRoot 17 18 panel17 panel18) upperCut17 = true

theorem Common8.folded (h : Common8) : Cell.Folded :=
  TreesOnly.folded ⟨h.lateral,
    ⟨h.low8,h.high8,
     h.low9,h.high9,
     h.low10,h.high10,
     h.low11,h.high11,
     h.low12,h.high12,
     lower13,upper13,
     h.low15,h.high15,
     h.low16,h.high16,
     h.low17,h.high17,
     lower14⟩⟩
#print axioms Common8.folded
end Thomson18.Marked.Special.Exterior
