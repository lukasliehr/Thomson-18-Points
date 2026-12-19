import T18.GraphBoundsMarkedUnary
import T18.GraphBoundsMarkedPair11
import T18.GraphBoundsMarkedBreak
import T18.GraphBoundsMarkedCuts

noncomputable section
namespace Thomson18.Marked.Special
open CAP CAP.Bernstein Crossing
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Wordupper10

noncomputable def wordA : ℤ := closed_int% (Frozen.num (paramsC 10 11 14) (Swap.fastLeft (endpoint 10) panel10))
theorem checkedA : Frozen.num (paramsC 10 11 14) (Swap.fastLeft (endpoint 10) panel10) = wordA := by decide +kernel
theorem checkedB : Frozen.num (paramsC 10 11 14) (Swap.fastLeft (endpoint 11) panel11) = Wordupper11.wordA := Wordupper11.checkedA

end Wordupper10

theorem upper10 : checked 10 11 14 (largeRoot 10 11 panel10 panel11) upperCut10 = true := by
  apply Frozen.sound (Swap.hi_eq 10 11 panel10 panel11)
  simp only [Frozen.test,Swap.hi,Swap.top,side,combine,Frozen.num_add,Frozen.num_mul,
    Wordupper10.checkedA,Wordupper10.checkedB]
  decide +kernel
#print axioms upper10

namespace Wordlower10

noncomputable def wordAx : ℤ := closed_int% (Frozen.num (paramsC 10 11 18) (Swap.on (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAx : Frozen.num (paramsC 10 11 18) (Swap.on (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAx := by decide +kernel

noncomputable def wordAy : ℤ := closed_int% (Frozen.num (paramsC 10 11 18) (Swap.on (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAy : Frozen.num (paramsC 10 11 18) (Swap.on (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAy := by decide +kernel

noncomputable def wordAz : ℤ := closed_int% (Frozen.num (paramsC 10 11 18) (Swap.on (endpoint 10) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem okAz : Frozen.num (paramsC 10 11 18) (Swap.on (endpoint 10) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = wordAz := by decide +kernel

noncomputable def wordAd : ℤ := closed_int% (Frozen.num (paramsC 10 11 18) (Box12.Cache.correction (endpoint 10) panel10.patch panel10.patch panel10.patch))
theorem okAd : Frozen.num (paramsC 10 11 18) (Box12.Cache.correction (endpoint 10) panel10.patch panel10.patch panel10.patch) = wordAd := by decide +kernel

noncomputable def wordAr : ℤ := closed_int% (Frozen.num (paramsC 10 11 18) (extRe (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAr : Frozen.num (paramsC 10 11 18) (extRe (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAr := by decide +kernel

noncomputable def wordAs : ℤ := closed_int% (Frozen.num (paramsC 10 11 18) (extRe (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAs : Frozen.num (paramsC 10 11 18) (extRe (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAs := by decide +kernel

noncomputable def wordAi : ℤ := closed_int% (Frozen.num (paramsC 10 11 18) (extIm (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAi : Frozen.num (paramsC 10 11 18) (extIm (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAi := by decide +kernel

noncomputable def wordAj : ℤ := closed_int% (Frozen.num (paramsC 10 11 18) (extIm (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAj : Frozen.num (paramsC 10 11 18) (extIm (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAj := by decide +kernel
theorem okBx : Frozen.num (paramsC 10 11 18) (Swap.on (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower11.wordAx := Wordlower11.okAx
theorem okBy : Frozen.num (paramsC 10 11 18) (Swap.on (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower11.wordAy := Wordlower11.okAy
theorem okBz : Frozen.num (paramsC 10 11 18) (Swap.on (endpoint 11) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = Wordlower11.wordAz := Wordlower11.okAz
theorem okBd : Frozen.num (paramsC 10 11 18) (Box12.Cache.correction (endpoint 11) panel11.patch panel11.patch panel11.patch) = Wordlower11.wordAd := Wordlower11.okAd
theorem okBr : Frozen.num (paramsC 10 11 18) (extRe (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower11.wordAr := Wordlower11.okAr
theorem okBs : Frozen.num (paramsC 10 11 18) (extRe (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower11.wordAs := Wordlower11.okAs
theorem okBi : Frozen.num (paramsC 10 11 18) (extIm (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower11.wordAi := Wordlower11.okAi
theorem okBj : Frozen.num (paramsC 10 11 18) (extIm (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower11.wordAj := Wordlower11.okAj

end Wordlower10

theorem lower10 : checked 10 11 18 (smallRoot 10 11 panel10 panel11) lowerCut10 = true := by
  apply Frozen.sound (Swap.lo_eq 10 11 panel10 panel11)
  simp only [Frozen.test,Swap.lo,Swap.top,side,combine,Swap.fastLeft,Swap.outer,rhs,
    Frozen.num_add,Frozen.num_mul,Frozen.sub_num,Frozen.neg_num,
    Wordlower10.okAx,Wordlower10.okAy,Wordlower10.okAz,Wordlower10.okAd,
    Wordlower10.okAr,Wordlower10.okAs,Wordlower10.okAi,Wordlower10.okAj,
    Wordlower10.okBx,Wordlower10.okBy,Wordlower10.okBz,Wordlower10.okBd,
    Wordlower10.okBr,Wordlower10.okBs,Wordlower10.okBi,Wordlower10.okBj]
  decide +kernel
#print axioms lower10

theorem common10 : Band 10 11 := proved valid10 valid11 lower10 upper10
#print axioms common10
end Thomson18.Marked.Special

/-! The remaining common intervals and the lateral checks. -/
namespace Thomson18.Marked.Special.Exterior
structure Common5 : Prop where
  lateral : Lateral
  low8 : checked 8 9 18 (smallRoot 8 9 panel8 panel9) lowerCut8 = true
  high8 : checked 8 9 14 (largeRoot 8 9 panel8 panel9) upperCut8 = true
  low9 : checked 9 10 18 (smallRoot 9 10 panel9 panel10) lowerCut9 = true
  high9 : checked 9 10 14 (largeRoot 9 10 panel9 panel10) upperCut9 = true
  low15 : checked 15 16 18 (smallRoot 15 16 panel15 panel16) lowerCut15 = true
  high15 : checked 15 16 14 (largeRoot 15 16 panel15 panel16) upperCut15 = true
  low16 : checked 16 17 18 (smallRoot 16 17 panel16 panel17) lowerCut16 = true
  high16 : checked 16 17 14 (largeRoot 16 17 panel16 panel17) upperCut16 = true
  low17 : checked 17 18 18 (smallRoot 17 18 panel17 panel18) lowerCut17 = true
  high17 : checked 17 18 14 (largeRoot 17 18 panel17 panel18) upperCut17 = true

theorem Common5.folded (h : Common5) : Cell.Folded :=
  TreesOnly.folded ⟨h.lateral,
    ⟨h.low8,h.high8,
     h.low9,h.high9,
     lower10,upper10,
     lower11,upper11,
     lower12,upper12,
     lower13,upper13,
     h.low15,h.high15,
     h.low16,h.high16,
     h.low17,h.high17,
     lower14⟩⟩
#print axioms Common5.folded
end Thomson18.Marked.Special.Exterior
